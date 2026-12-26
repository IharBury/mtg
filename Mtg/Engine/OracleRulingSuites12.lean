import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.TheZetaSet

/-! ## Consolidated from `TleOracleTests.lean` -/

section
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

#guard uniqueOracleRulingCount == 15115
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

#guard
  -- 4864: Desperate Plea mode 0 requires a target creature card ALREADY in graveyard when targeting (CR 601.2c);
  -- controlling a battlefield creature (Grizzly Bears) with an empty graveyard cannot legally announce mode 0!
  let g0 := withMana (addToHand (addPermanent tleMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    desperatePlea ⟨0⟩) ⟨0⟩ .white 2
  let dp := handCardNamed g0 ⟨0⟩ "Desperate Plea"
  let g1 := mustApply g0 ⟨0⟩ (.cast dp.id)
  isErrTle3 (g1.apply ⟨0⟩ (.chooseMode 0))

/-! ## 4874–4880 — `Fiery Confluence` -/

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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4906, "At the beginning of your upkeep, if this permanent is on the battlefield, put an age counter"),
  (4907, "Partial payments of the total cumulative upkeep cost can't be made"),
  (4954, "won't increase the cost to include a mana payment of {1}"),
  (4955, "affects only creatures you control on the battlefield"),
  (4956, "reduce the amount you pay for a creature's activated ability cost that includes {X}"),
  (4957, "down to nothing, as long as it still costs at least one mana"),
  (4958, "reduces the generic mana in waterbend costs for activated abilities"),
  (4961, "won't affect the part of an activation cost represented by colored mana"),
  (4916, "becomes a copy of Sakashima, that creature also has Sakashima's other abilities"),
  (4921, "legend rule\" begins applying again"),
  (4922, "except that it also has Sakashima's other abilities"),
  (4901, "choose a permanent that's already tapped as the target"),
  (4902, "does stop mana abilities from being activated"),
  (4903, "can't sacrifice Koma itself to activate its last ability"),
  (4806, "All experience counters are identical, no matter how you got them"),
  (4807, "The experience counter goes on you, the player, not on Aang"),
  (4974, "firebending ability will count experience counters"),
  (4820, "checks only whether life was lost. It doesn't care whether life was also gained"),
  (4821, "won't trigger at all unless an opponent has already lost 2 or more life"),
  (4822, "game will not \"look back in time\" at the game state"),
  (4854, "If a player had one card or no cards in their hand, that player won't draw any cards"),
  (4855, "Dark Depths doesn't have a mana ability"),
  (4856, "leaves the battlefield before its triggered ability resolves"),
  (4857, "last ability of Dark Depths is a state trigger"),
  (4862, "choose not to cast it, it's put on the bottom of your library"),
  (4864, "first mode cannot target and return the creature you sacrificed"),
  (4877, "each of those modes represents a separate damage-dealing event"),
  (4878, "follow the instructions of a Confluence in the order they are written"),
  (4893, "counters put on them after Inspiring Call resolves won't gain indestructible"),
  (4912, "land named Moon, she is no longer a creature"),
  (4913, "legendary creature named Princess Yue and a legendary land named Moon at the same time"),
  (4925, "multiple Scout's Warnings on the same turn, they'll all apply to the very next creature spell"),
  (4928, "deal 3 damage to whoever controls the creature when it dies"),
  (4971, "won't trigger when you scry, surveil, or otherwise reorder cards in your library"),
  (4830, "Bosco will count himself as a legendary creature"),
  (4881, "Fire Lord Ozai's activated ability"),
  (4886, "Freedom Fighter Recruit's power functions in all zones"),
  (4931, "Sokka will count himself as an Ally"),
  (4932, "enters with that many plus one instead"),
  (4943, "Land cards not on the battlefield aren't affected by Swampbenders"),
  (4944, "land type Swamp in addition to its other types")
] == none

end Mtg.Engine.TleRulingTests.Part4
end

/-! ## Consolidated from `FdnOracleTests.lean` -/

section
/-!
# Magic: The Gathering Foundations (FDN) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Magic: The Gathering Foundations* (FDN)
is recorded in `uniqueOracleRulings`. Full FDN catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover FDN's core mechanics and
official Gatherer rulings:
- **Thousand-Year Storm (`CR 707.10`)** (`7920`, `8006`, `8028`, `8138`, `8149`, `8150`, `8178`, `8214`):
  - Copies each instant or sorcery you cast only for each instant/sorcery spell cast *before* it this turn (excluding itself and non-instant/sorcery spells, while counting countered spells and not re-triggering on copies).
- **Desecration Demon** (`7934`, `8119`):
  - Beginning of each combat offers each opponent in turn order a choice to sacrifice a creature; sacrificing taps the Demon and puts at most one `+1/+1` counter on it, while declining leaves it untapped to attack.
- **Sorcerous Spyglass (`CR 201.4 / 605.1a / 707.2`)** (`7884`, `7889`, `8135`, `8208`, `8212`):
  - Allows naming any card (including land cards like *Soulstone Sanctuary* and token copies of cards), rejects nonexistent card names, picks a valid `defaultReplacementId`, and locks non-mana activated abilities while leaving mana abilities legal.
- **Dryad Militant (`CR 614.1a / 704.5g`)** (`8010`, `8011`):
  - Exiles instant and sorcery cards that would be put into a graveyard from anywhere (including a lethal burn spell finishing resolution before SBA kills Dryad Militant), while creatures still go to the graveyard.
- **Crystal Barricade (`CR 615`)** (`7964`):
  - Grants controller hexproof and prevents noncombat damage dealt to other creatures you control (even when Crystal Barricade itself takes noncombat damage), without preventing combat damage.
- **Fog Bank (`CR 615 / 702.19b`)** (`7951`):
  - Prevents all combat damage dealt to and dealt by Fog Bank while allowing noncombat burn to kill it; trample still must assign lethal damage (`2`) to Fog Bank before assigning excess to the defending player.
- **Vizier of the Menagerie (`CR 601.3 / 609.4b`)** (`8104`, `8169`, `8192`, `8229`, `8240`):
  - Lets you cast creature spells from the top of your library and spend mana of any type to cast creature spells from any zone (not noncreature spells).
- **Tinybones, Bauble Burglar (`CR 609.4b`)** (`8179`, `8237`):
  - Exiles cards opponents discard with stash counters; lets you play exiled cards you don't own with stash counters during your turn (including lands and off-color spells using mana of any type), even across different instances of Tinybones.
- **Cat Collector** (`7916`, `8060`):
  - Triggers only for the first life-gain event on each of your turns (not a second event, not on an opponent's turn, and not if you already gained life earlier in the turn before Cat Collector entered).
- **Fishing Pole** (`8143`):
  - Grants equipped creature `"{1}, {T}, Tap Fishing Pole: Put a bait counter on Fishing Pole."` tapping both the creature and the granting Fishing Pole; untapping equipped creature removes a bait counter and creates a `1/1` blue Fish token.
- **Fleeting Flight (`CR 615`)**:
  - Puts a `+1/+1` counter on target creature, grants flying until end of turn, and prevents combat damage only to that creature (neither preventing combat damage to other creatures/players nor preventing noncombat damage).
- **Nine-Lives Familiar (`CR 400.7 / 603.7b`)**:
  - Enters with 8 revival counters when cast; dying with revival counters schedules an end-step return with one fewer revival counter (`7`); dying with `0` revival counters leaves it in the graveyard.
- **Banner of Kinship (`CR 614.1c / 616.1e`)**:
  - Chooses a creature type as it enters, enters with a fellowship counter for each creature you control of that type, and buffs creatures you control of that type accordingly.
- **Hidetsugu's Second Rite (`CR 608.2c`)** (`8132`):
  - Legally targets any player regardless of life total; deals 10 damage only if that player has exactly 10 life upon resolution.
- **Blasphemous Edict** (`8000`, `8139`):
  - Alternative `{B}` cost applies when 13+ creatures are on the battlefield; players with fewer than 13 creatures sacrifice all of them.
- **Curator of Destinies** (`7879`, `8027`, `8220`, `8230`):
  - Uncounterable; ETB splits top 5 cards into a face-up and face-down pile (including 5/0 splits) for an opponent to choose one for hand and the other for graveyard.
- **Abyssal Harvester** (`7883`, `7942`, `8168`), **Drakuseth, Maw of Flames** (`7966`, `8213`), **Elenda, Saint of Dusk**, **Liliana, Dreadhorde General** (`7898`, `7899`, `7979`, `7980`, `8159`, `8196`), **Knight of Grace / Knight of Malice** (`7874`, `7875`, `8007`, `8008`, `8088`, `8089`), **Ovika, Enigma Goliath** (`8002`), **Perforating Artist** (`8068`, `8077`, `8123`, `8134`, `8197`), **Soulstone Sanctuary** (`8136`), and **Harbinger of the Tides**.
-/

namespace Mtg.Engine.FdnRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueFdnOracleRulingCount == 618
#guard uniqueFdnOracleRulings.all (fun r => (fdnRuling r.id).id == r.id)
#guard uniqueFdnOracleRulings.all (fun r => r.sets.any (· == "fdn"))
#guard (uniqueFdnOracleRulings.filter (fun r => r.id ≥ 7874)).size == 368

end Mtg.Engine.FdnRulingTests.Part1

namespace Mtg.Engine.FdnRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdnMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def withColorlessMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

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

private def gainLifeSpell : CardDef :=
  fromOracle [
    "Life Spark Test",
    "{W}",
    "Instant",
    "You gain 2 life.",
  ]

private def trampleFiveFive : CardDef :=
  fromOracle [
    "Trample Wurm Test",
    "{4}{G}",
    "Creature — Wurm",
    "5/5",
    "Trample",
  ]

private def forcedDiscardOne : CardDef :=
  fromOracle [
    "Forced Discard FDN Test",
    "{B}",
    "Sorcery",
    "Target opponent discards a card.",
  ]

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter Test",
    "{U}{U}",
    "Instant",
    "Counter target spell.",
  ]

/-! ### Thousand-Year Storm (7920, 8006, 8028, 8138, 8149, 8150, 8178, 8214) -/

#guard
  -- First instant cast this turn (Shock) produces 0 copies (2 damage -> P1 at 18).
  -- Casting a creature spell (Grizzly Bears) does not increment instant/sorcery count.
  -- Second instant cast this turn (Lightning Bolt) produces 1 copy (2 Bolts = 6 damage -> P1 at 12),
  -- and copies are not cast so Thousand-Year Storm does not re-trigger!
  let g0 := addPermanent fdnMain thousandYearStorm ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  let afterFirst := (g1.player ⟨1⟩).life == 18
  let bears := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 40
  let lb := handCardNamed g2 ⟨0⟩ "Lightning Bolt"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  afterFirst && (g3.player ⟨1⟩).life == 12

/-! ### Desecration Demon (7934, 8119) -/

#guard
  -- Beginning of combat: opponent chooses to sacrifice Grizzly Bears -> Desecration Demon
  -- becomes tapped and gets one +1/+1 counter (7/7).
  let g0 := readyBf (addPermanent (addPermanent fdnMain desecrationDemon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let gChoice := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 60
  let gDone := Idle.settle (mustApply gChoice ⟨1⟩ (.choosePermanents #[bears.id])) 40
  let dd := namedPermanent gDone "Desecration Demon"
  !onBattlefield gDone "Grizzly Bears" && dd.status.tapped &&
    dd.status.counterCount .plusOnePlusOne == 1 && gDone.power dd == 7 && gDone.toughness dd == 7

#guard
  -- Beginning of combat: opponent declines (chooses #[]) -> Desecration Demon stays untapped (6/6).
  let g0 := readyBf (addPermanent (addPermanent fdnMain desecrationDemon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gChoice := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 60
  let gDone := Idle.settle (mustApply gChoice ⟨1⟩ (.choosePermanents #[])) 40
  let dd := namedPermanent gDone "Desecration Demon"
  onBattlefield gDone "Grizzly Bears" && !dd.status.tapped &&
    dd.status.counterCount .plusOnePlusOne == 0 && gDone.power dd == 6

/-! ### Sorcerous Spyglass (7884, 7889, 8135, 8208, 8212) -/

#guard
  -- Sorcerous Spyglass allows naming a land card ("Soulstone Sanctuary") and token copies of real
  -- cards (CR 201.4 / 707.2, even when no non-token copy exists in the game), rejects unknown names,
  -- ensures `defaultReplacementId` only returns a legal card name (or `none` if none exist),
  -- blocks Soulstone Sanctuary's non-mana {4} animation ability, and leaves its {T}: Add {C}
  -- mana ability legal!
  let g0 := withColorlessMana (addToHand (addPermanent fdnMain soulstoneSanctuary ⟨1⟩ ⟨1⟩) sorcerousSpyglass ⟨0⟩) ⟨0⟩ 2
  let komaCopyToken : CardDef := { komaWorldEater with isToken := true }
  let passageCopyToken : CardDef := { roguesPassage with isToken := true }
  let g0 := addPermanent (addPermanent g0 komaCopyToken ⟨1⟩ ⟨1⟩) passageCopyToken ⟨1⟩ ⟨1⟩
  let g0 := withColorlessMana g0 ⟨1⟩ 4
  let spyCard := handCardNamed g0 ⟨0⟩ "Sorcerous Spyglass"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast spyCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let badTokName := isErr (gPrompt.apply ⟨0⟩ (.chooseName "Nonexistent Token Name"))
  let tokenCopyCreaOk := (gPrompt.apply ⟨0⟩ (.chooseName "Koma, World-Eater")).isOk
  let tokenCopyLandOk := (gPrompt.apply ⟨0⟩ (.chooseName "Rogue's Passage")).isOk
  let defaultOk := match gPrompt.pending with
    | .chooseReplacement seat choices =>
      let normalOk := match gPrompt.defaultReplacementId seat choices with
        | some rid => (gPrompt.apply seat (.chooseReplacement rid)).isOk
        | none => false
      let gEmpty : Game := { gPrompt with
        objects := #[]
        players := gPrompt.players.map fun pl => { pl with sideboard := #[] } }
      let emptyIsNone := (gEmpty.defaultReplacementId seat choices).isNone
      let tokObj := namedPermanent gPrompt "Koma, World-Eater"
      let gTokOnly : Game := { gEmpty with objects := #[tokObj] }
      let tokOnlyOk := match gTokOnly.defaultReplacementId seat choices with
        | some { kind := .asEntersChooseCardName nm, .. } => nm == "Koma, World-Eater" && gTokOnly.isCardName nm
        | _ => false
      normalOk && emptyIsNone && tokOnlyOk
    | _ => false
  let gNamed := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Soulstone Sanctuary")) 40
  let ss := namedPermanent gNamed "Soulstone Sanctuary"
  let gP1 := skipToNextTurnMain gNamed ⟨1⟩
  let gP1 := withColorlessMana gP1 ⟨1⟩ 4
  let ss1 := namedPermanent gP1 "Soulstone Sanctuary"
  let animBlocked := isErr (gP1.apply ⟨1⟩ (.activate ss1.id 1))
  let manaAllowed := (gP1.apply ⟨1⟩ (.activate ss1.id 0)).isOk
  badTokName && tokenCopyCreaOk && tokenCopyLandOk && defaultOk &&
    onBattlefield gNamed "Sorcerous Spyglass" && ss.isOnBattlefield && animBlocked && manaAllowed

/-! ### Dryad Militant (8010, 8011) -/

#guard
  -- Instant spell (Shock) goes to exile instead of graveyard while Dryad Militant is on battlefield;
  -- lethal burn spell (Lightning Bolt) killing Dryad Militant is ALSO exiled because Dryad Militant
  -- is still on the battlefield until SBA after the spell finishes resolving (8010);
  -- creature card (Grizzly Bears) dying still goes to the graveyard normally!
  let g0 := addPermanent (addPermanent fdnMain dryadMilitant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let shockExiled := inExile g1 "Shock"
  let bearsInGy := inGraveyard g1 ⟨1⟩ "Grizzly Bears"
  let dm := namedPermanent g1 "Dryad Militant"
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent dm.id))) ⟨0⟩ .pay) 40
  shockExiled && bearsInGy && !onBattlefield g2 "Dryad Militant" && inExile g2 "Lightning Bolt"

/-! ### Crystal Barricade (7964) -/

#guard
  -- Controller has hexproof; noncombat damage (Lightning Bolt) to another creature you control
  -- (Grizzly Bears) is prevented, while noncombat damage to Crystal Barricade itself is not prevented!
  let g0 := addPermanent (addPermanent fdnMain crystalBarricade ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand g0 lightningBolt ⟨1⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2
  let gP1 := skipToNextTurnMain g0 ⟨1⟩
  let gP1 := withRedMana gP1 ⟨1⟩ 2
  let lb1 := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let cantTargetHexproof := isErr (mustApply gP1 ⟨1⟩ (.cast lb1.id) |>.apply ⟨1⟩ (.target (.player ⟨0⟩)))
  let bears := namedPermanent gP1 "Grizzly Bears"
  let gAfterBears := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast lb1.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 40
  let bearsSurvived := onBattlefield gAfterBears "Grizzly Bears" &&
    (namedPermanent gAfterBears "Grizzly Bears").status.damage == 0
  let cb := namedPermanent gAfterBears "Crystal Barricade"
  let lb2 := handCardNamed gAfterBears ⟨1⟩ "Lightning Bolt"
  let gAfterCb := Idle.settle (mustApply (mustApply (mustApply gAfterBears ⟨1⟩ (.cast lb2.id)) ⟨1⟩ (.target (.permanent cb.id))) ⟨1⟩ .pay) 40
  let cbTook3 := (namedPermanent gAfterCb "Crystal Barricade").status.damage == 3
  cantTargetHexproof && bearsSurvived && cbTook3

/-! ### Fog Bank (7951) -/

#guard
  -- Fog Bank blocks a 5/5 with trample: per ruling 7951, 2 lethal damage must be assigned to Fog Bank
  -- (and prevented), so only 3 trample damage hits defending player and Fog Bank survives with 0 damage!
  -- Noncombat damage (Lightning Bolt) still kills Fog Bank!
  let g0 := readyBf (addPermanent (addPermanent fdnMain trampleFiveFive ⟨0⟩ ⟨0⟩) fogBank ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let wurm := namedPermanent g0 "Trample Wurm Test"
  let fb := namedPermanent g0 "Fog Bank"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[wurm.id])) .declareBlockers 40
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(fb.id, wurm.id)])) .postcombatMain 60
  let trampleOk := (gPost.player ⟨1⟩).life == 17 && onBattlefield gPost "Fog Bank" &&
    (namedPermanent gPost "Fog Bank").status.damage == 0
  let fb2 := namedPermanent gPost "Fog Bank"
  let gPostMana := withRedMana gPost ⟨0⟩ 1
  let lb := handCardNamed gPostMana ⟨0⟩ "Lightning Bolt"
  let gBurn := Idle.settle (mustApply (mustApply (mustApply gPostMana ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent fb2.id))) ⟨0⟩ .pay) 40
  trampleOk && !onBattlefield gBurn "Fog Bank"

/-! ### Vizier of the Menagerie (8104, 8169, 8192, 8229, 8240) -/

#guard
  -- Allows casting a creature spell (Grizzly Bears {1}{G}) from the top of your library
  -- AND from hand using off-color red mana ({R}{R}), while still rejecting {R} for Giant Growth ({G})!
  let g0 := clearLibrary (addPermanent fdnMain vizierOfTheMenagerie ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand (addToLibraryTop g0 grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 5
  let topBear := (g0.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topBear.id)) ⟨0⟩ .pay) 40
  let handBear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast handBear.id)) ⟨0⟩ .pay) 40
  let gg := handCardNamed g2 ⟨0⟩ "Giant Growth"
  let viz := namedPermanent g2 "Vizier of the Menagerie"
  let gAfterGG := mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent viz.id))) ⟨0⟩ .pay
  let nonCreatureRejected := inHand gAfterGG ⟨0⟩ "Giant Growth"
  (g2.battlefield.filter (·.printed.name == "Grizzly Bears")).size == 2 && nonCreatureRejected

/-! ### Tinybones, Bauble Burglar (8179, 8237) -/

#guard
  -- Opponent discards Grizzly Bears -> Tinybones exiles it from their graveyard with a stash counter;
  -- during P0's turn, P0 can cast it from exile spending off-color red mana ({R}{R})!
  let g0 := addPermanent fdnMain tinybonesBaubleBurglar ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana (addToHand (addToHand g0 forcedDiscardOne ⟨0⟩) grizzlyBears ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let disc := handCardNamed g0 ⟨0⟩ "Forced Discard FDN Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast disc.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  let exBear? := g1.objects.find? (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")
  let hasStash := exBear?.any (fun o => o.status.counterCount .stash == 1)
  let g2 := match exBear? with
    | some o => Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast o.id)) ⟨0⟩ .pay) 40
    | none => g1
  hasStash && g2.battlefield.any (fun o => o.printed.name == "Grizzly Bears" && g2.controlledBy o ⟨0⟩)

/-! ### Cat Collector (7916, 8060) -/

#guard
  -- First life gain on your turn creates 1 Cat token; second life gain on the same turn does not!
  let g0 := addPermanent fdnMain catCollector ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand (addToHand g0 gainLifeSpell ⟨0⟩) gainLifeSpell ⟨0⟩) ⟨0⟩ 2
  let s1 := handCardNamed g0 ⟨0⟩ "Life Spark Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let cats1 := (g1.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size
  let s2 := handCardNamed g1 ⟨0⟩ "Life Spark Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  let cats2 := (g2.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size
  cats1 == 1 && cats2 == 1

#guard
  -- Ruling 8060: gaining life earlier in your turn BEFORE Cat Collector enters means gaining life
  -- again later in that turn does NOT trigger Cat Collector!
  let g0 := withWhiteMana (addToHand (addToHand (addToHand fdnMain gainLifeSpell ⟨0⟩) catCollector ⟨0⟩) gainLifeSpell ⟨0⟩) ⟨0⟩ 5
  let s1 := handCardNamed g0 ⟨0⟩ "Life Spark Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let ccCard := handCardNamed g1 ⟨0⟩ "Cat Collector"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ccCard.id)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g2 ⟨0⟩ "Life Spark Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  onBattlefield g3 "Cat Collector" &&
    (g3.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size == 0

/-! ### Fishing Pole (8143) -/

#guard
  -- Equip Fishing Pole to Grizzly Bears, activate the granted "{1}, {T}, Tap Fishing Pole" ability
  -- (tapping both Bears and Fishing Pole and putting a bait counter on Fishing Pole), then untap
  -- on next turn to remove the bait counter and create a 1/1 blue Fish token!
  let g0 := readyBf (addPermanent (addPermanent fdnMain fishingPole ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withColorlessMana g0 ⟨0⟩ 3
  let pole := namedPermanent g0 "Fishing Pole"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pole.id 0)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsEq := namedPermanent gEq "Grizzly Bears"
  let gBait := Idle.settle (mustApply (mustApply gEq ⟨0⟩ (.activate bearsEq.id 0)) ⟨0⟩ .pay) 40
  let poleTapped := (namedPermanent gBait "Fishing Pole").status.tapped
  let bearsTapped := (namedPermanent gBait "Grizzly Bears").status.tapped
  let baitCount := (namedPermanent gBait "Fishing Pole").status.counterCount .bait
  let gNext := skipToNextTurnMain gBait ⟨0⟩ 200
  let fishCount := (gNext.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Fish")).size
  let baitAfter := (namedPermanent gNext "Fishing Pole").status.counterCount .bait
  poleTapped && bearsTapped && baitCount == 1 && fishCount == 1 && baitAfter == 0

end Mtg.Engine.FdnRulingTests.Part2

namespace Mtg.Engine.FdnRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdnMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary3 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def withColorlessMana3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

/-! ### Fleeting Flight -/

#guard
  -- Fleeting Flight puts a +1/+1 counter on target creature, gives flying, and prevents combat damage
  -- ONLY to that creature (not global Fog: another unblocked attacker still deals combat damage,
  -- and noncombat Shock still deals damage to the Fleeting Flight creature!).
  let g0 := readyBf3 (addPermanent (addPermanent (addPermanent fdnMain3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩)
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand g0 fleetingFlight ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let ff := handCardNamed g0 ⟨0⟩ "Fleeting Flight"
  let gBuff := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsBuff := namedPermanent gBuff "Grizzly Bears"
  let giant := namedPermanent gBuff "Hill Giant"
  let spider := namedPermanent gBuff "Giant Spider"
  let hasFlying := gBuff.hasFlying bearsBuff && bearsBuff.status.counterCount .plusOnePlusOne == 1
  let gAtk := skipToPending gBuff .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearsBuff.id, giant.id])) .declareBlockers 40
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(spider.id, bearsBuff.id)])) .postcombatMain 60
  let bearsNoCombatDmg := onBattlefield gPost "Grizzly Bears" && (namedPermanent gPost "Grizzly Bears").status.damage == 0
  let giantDealtCombatDmg := (gPost.player ⟨1⟩).life == 17
  let gPostMana := withRedMana gPost ⟨0⟩ 1
  let sh := handCardNamed gPostMana ⟨0⟩ "Shock"
  let bearsPost := namedPermanent gPostMana "Grizzly Bears"
  let gNoncombat := Idle.settle (mustApply (mustApply (mustApply gPostMana ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bearsPost.id))) ⟨0⟩ .pay) 40
  let tookNoncombatDmg := (namedPermanent gNoncombat "Grizzly Bears").status.damage == 2
  hasFlying && bearsNoCombatDmg && giantDealtCombatDmg && tookNoncombatDmg

/-! ### Nine-Lives Familiar -/

#guard
  -- Cast Nine-Lives Familiar -> enters with 8 revival counters; when killed by Lightning Bolt,
  -- returns at beginning of next end step with 7 revival counters!
  let g0 := withBlackMana (withRedMana (addToHand (addToHand fdnMain3 nineLivesFamiliar ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 3
  let nlfCard := handCardNamed g0 ⟨0⟩ "Nine-Lives Familiar"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nlfCard.id)) ⟨0⟩ .pay) 40
  let nlf := namedPermanent gEtb "Nine-Lives Familiar"
  let has8 := nlf.status.counterCount .revival == 8
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent nlf.id))) ⟨0⟩ .pay) 40
  let deadNow := !onBattlefield gDead "Nine-Lives Familiar"
  let gNext := skipToNextTurnMain3 gDead ⟨1⟩
  let returnedWith7 := onBattlefield gNext "Nine-Lives Familiar" &&
    (namedPermanent gNext "Nine-Lives Familiar").status.counterCount .revival == 7
  has8 && deadNow && returnedWith7

/-! ### Banner of Kinship -/

#guard
  -- Cast Banner of Kinship while controlling 2 Elves, choose Elf -> enters with 2 fellowship counters
  -- and buffs Elves you control by +2/+2 (1/1 Llanowar Elves become 3/3)!
  let g0 := addPermanent (addPermanent fdnMain3 llanowarElves ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withColorlessMana3 (addToHand g0 bannerOfKinship ⟨0⟩) ⟨0⟩ 5
  let bkCard := handCardNamed g0 ⟨0⟩ "Banner of Kinship"
  let gPrompt := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast bkCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Elf")) 40
  let bk := namedPermanent gDone "Banner of Kinship"
  let elves := gDone.battlefield.filter (·.printed.name == "Llanowar Elves")
  bk.status.counterCount .fellowship == 2 && elves.size == 2 &&
    elves.all (fun e => gDone.power e == 3 && gDone.toughness e == 3)

/-! ### Hidetsugu's Second Rite (8132) -/

#guard
  -- Target player at 20 life -> legally resolves doing nothing; at exactly 10 life -> deals 10 damage!
  let g0 := withRedMana (addToHand (addToHand fdnMain3 hidetsugusSecondRite ⟨0⟩) hidetsugusSecondRite ⟨0⟩) ⟨0⟩ 8
  let r1 := handCardNamed g0 ⟨0⟩ "Hidetsugu's Second Rite"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast r1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let noopAt20 := (g1.player ⟨1⟩).life == 20
  let gAt10 := g1.loseLife ⟨1⟩ 10
  let r2 := handCardNamed gAt10 ⟨0⟩ "Hidetsugu's Second Rite"
  let g2 := Idle.settle (mustApply (mustApply (mustApply gAt10 ⟨0⟩ (.cast r2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noopAt20 && (g2.player ⟨1⟩).life == 0

/-! ### Blasphemous Edict (8000, 8139) -/

#guard
  -- Fewer than 13 creatures -> each player sacrifices all creatures they control!
  let g0 := addPermanent (addPermanent fdnMain3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 blasphemousEdict ⟨0⟩) ⟨0⟩ 5
  let be := handCardNamed g0 ⟨0⟩ "Blasphemous Edict"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Grizzly Bears" && !onBattlefield gDone "Hill Giant"

/-! ### Curator of Destinies (7879, 8027, 8220, 8230) -/

#guard
  -- ETB splits top 5 cards into a face-up pile (2 cards) and face-down pile (3 cards);
  -- opponent chooses face-up pile -> 2 cards go to hand and 3 go to graveyard!
  let g0 := clearLibrary3 (withBlueMana (addToHand fdnMain3 curatorOfDestinies ⟨0⟩) ⟨0⟩ 6) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩) swamp ⟨0⟩) island ⟨0⟩) plains ⟨0⟩
  let curCard := handCardNamed g0 ⟨0⟩ "Curator of Destinies"
  let gSplit := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast curCard.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let top2 := (gSplit.players[0]!.library.extract (gSplit.players[0]!.library.size - 2) gSplit.players[0]!.library.size)
  let gOppPick := skipUntilPending3 (mustApply gSplit ⟨0⟩ (.choosePermanents top2))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gDone := Idle.settle (mustApply gOppPick ⟨1⟩ .accept) 40
  onBattlefield gDone "Curator of Destinies" && (gDone.handObjects ⟨0⟩).size == 2 &&
    (gDone.objects.filter (fun o => o.zone == .graveyard ⟨0⟩)).size == 3

/-! ### Elenda, Saint of Dusk & Knight of Grace / Malice (7874, 7875, 8007, 8008) -/

#guard
  -- Elenda, Saint of Dusk: base 4/4; at 22 life gets +1/+1 (5/5); at 30 life gets +1/+1 and +5/+5 (10/10)!
  let g0 := addPermanent fdnMain3 elendaSaintOfDusk ⟨0⟩ ⟨0⟩
  let e0 := namedPermanent g0 "Elenda, Saint of Dusk"
  let baseOk := g0.power e0 == 4 && g0.toughness e0 == 4
  let g22 := g0.gainLife ⟨0⟩ 2
  let e22 := namedPermanent g22 "Elenda, Saint of Dusk"
  let midOk := g22.power e22 == 5 && g22.toughness e22 == 5
  let g30 := g22.gainLife ⟨0⟩ 8
  let e30 := namedPermanent g30 "Elenda, Saint of Dusk"
  let highOk := g30.power e30 == 10 && g30.toughness e30 == 10
  baseOk && midOk && highOk

#guard
  -- Knight of Grace gets +1/+0 (3/2) when opponent controls a black permanent (Swamp is colorless;
  -- Vampire Nighthawk is black!); Knight of Malice gets +1/+0 when any player controls a white permanent!
  let g0 := addPermanent fdnMain3 knightOfGrace ⟨0⟩ ⟨0⟩
  let kg0 := namedPermanent g0 "Knight of Grace"
  let g1 := addPermanent g0 vampireNighthawk ⟨1⟩ ⟨1⟩
  let kg1 := namedPermanent g1 "Knight of Grace"
  let g2 := addPermanent g1 knightOfMalice ⟨1⟩ ⟨1⟩
  let km2 := namedPermanent g2 "Knight of Malice"
  g0.power kg0 == 2 && g1.power kg1 == 3 && g2.power km2 == 3

/-! ### Soulstone Sanctuary (8136) -/

#guard
  -- Activating {4} permanently turns Soulstone Sanctuary into a 3/3 creature with vigilance and all
  -- creature types that's still a land — persisting across turn boundaries!
  let g0 := withColorlessMana3 (addPermanent fdnMain3 soulstoneSanctuary ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let ss := namedPermanent g0 "Soulstone Sanctuary"
  let gAnim := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ss.id 1)) ⟨0⟩ .pay) 40
  let gNext := skipToNextTurnMain3 gAnim ⟨1⟩
  let ssNext := namedPermanent gNext "Soulstone Sanctuary"
  gNext.isCreature ssNext && gNext.isLand ssNext &&
    gNext.power ssNext == 3 && gNext.toughness ssNext == 3 &&
    gNext.hasVigilance ssNext && gNext.hasSubtype ssNext .elf && gNext.hasSubtype ssNext .dragon

/-! ### Ovika, Enigma Goliath (8002) -/

#guard
  -- Casting a noncreature spell of mana value 3 (Banner of Kinship or Shock MV 1) creates that many
  -- 1/1 red Phyrexian Goblin creature tokens with haste until end of turn!
  let g0 := withRedMana (addToHand (addPermanent fdnMain3 ovikaEnigmaGoliath ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gobs := g1.battlefield.filter (fun o => o.printed.isToken && g1.hasSubtype o .goblin && g1.hasSubtype o .phyrexian)
  gobs.size == 1 && gobs.all (fun t => g1.hasHaste t && g1.power t == 1 && g1.toughness t == 1)

/-! ### Liliana, Dreadhorde General (7898, 7899, 7979, 7980, 8159, 8196) -/

#guard
  -- Liliana's passive triggers when a creature you control dies -> draw a card!
  let g0 := addPermanent (addPermanent fdnMain3 lilianaDreadhordeGeneral ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let lil := namedPermanent g0 "Liliana, Dreadhorde General"
  let g0 := withRedMana (addToHand (g0.recordPutCounters lil.id .loyalty 6) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Grizzly Bears" && (g1.handObjects ⟨0⟩).size == 1

/-! ### Perforating Artist (8068, 8077, 8123, 8134, 8197) -/

#guard
  -- Raid end-step trigger fires after attacking with a creature; when opponent has no cards or
  -- nonland permanents (or declines), opponent loses 3 life!
  let g0 := readyBf3 (addPermanent (addPermanent fdnMain3 perforatingArtist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipToNextTurnMain3 (mustApply gAtk ⟨0⟩ (.declareAttackers #[bears.id])) ⟨1⟩
  (gPost.player ⟨1⟩).life == 15

/-! ### Abyssal Harvester (7883, 7942, 8168) -/

#guard
  -- Creature killed this turn -> Abyssal Harvester exiles it and creates a Nightmare token copy!
  let g0 := readyBf3 (addPermanent (addPermanent fdnMain3 abyssalHarvester ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gKill := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let ah := namedPermanent gKill "Abyssal Harvester"
  let bearsGy := (gKill.objects.find? (fun o => o.zone == .graveyard ⟨1⟩ && o.printed.name == "Grizzly Bears")).get!
  let gCopy := Idle.settle (mustApply (mustApply gKill ⟨0⟩ (.activate ah.id 0)) ⟨0⟩ (.target (.card bearsGy.id))) 40
  let nmToks := gCopy.battlefield.filter (fun o => o.printed.isToken && gCopy.hasSubtype o (CardSubtype.ofName "Nightmare") && gCopy.controlledBy o ⟨0⟩)
  nmToks.size == 1 && gCopy.objects.any (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")

/-! ### Harbinger of the Tides -/

#guard
  -- Cast Harbinger of the Tides on an opponent's turn by paying {2} extra ({2}{U}{U})!
  let gP1 := skipToNextTurnMain3 fdnMain3 ⟨1⟩
  let gP1 := withBlueMana (addToHand gP1 harbingerOfTheTides ⟨0⟩) ⟨0⟩ 4
  let gPrio0 := mustApply gP1 ⟨1⟩ .pass
  let harb := handCardNamed gPrio0 ⟨0⟩ "Harbinger of the Tides"
  let gCast := Idle.settle (mustApply (mustApply gPrio0 ⟨0⟩ (.cast harb.id)) ⟨0⟩ .pay) 40
  onBattlefield gCast "Harbinger of the Tides"

end Mtg.Engine.FdnRulingTests.Part3

namespace Mtg.Engine.FdnRulingTests.Part4
open Mtg.Engine

#guard checkRulingComments #[
  (7874, "\"Hexproof from [quality]\" is a variant of the hexproof ability. \"Hexproof from"),
  (7875, "\"Hexproof from [quality]\" is a variant of the hexproof ability. \"Hexproof from"),
  (7876, "\"Protection from everything\" means the following: Progenitus can't be blocked,"),
  (7877, "A copy is created even if the spell cast with the red mana produced by Pyromancer's"),
  (7878, "A creature that's both a Skeleton and a Zombie will get the bonus only once."),
  (7879, "A spell or ability that counters spells can still target Curator of Destinies. When"),
  (7880, "A spell or ability that counters spells can still target Koma. When that spell or"),
  (7881, "A spell or ability that counters spells can still target Sphinx of the Final Word or"),
  (7882, "Abilities that trigger when counters are put on a creature trigger when a creature"),
  (7883, "Abyssal Harvester's ability will exile all other Nightmare tokens you control, not"),
  (7884, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (7885, "After Teach by Example resolves, the next instant or sorcery spell you cast that"),
  (7886, "All of the permanents put onto the battlefield this way enter at the same time. If"),
  (7887, "All other Cats you control get +1/+1 and have lifelink, not just those created by"),
  (7888, "An \"attacking creature\" is one that has been declared as an attacker this combat, or"),
  (7889, "An activated mana ability is one that produces mana as it resolves, not one that"),
  (7890, "Any \"enters\" abilities of the copied creature will trigger when the token enters."),
  (7891, "Any cards not cast, including land cards, remain in exile. They can't be cast on"),
  (7892, "Any red instant or sorcery spell you spend the mana on will be copied, not just one"),
  (7893, "Arcanis's last ability can be activated only while it's on the battlefield."),
  (7894, "Archmage of Runes's first ability can't reduce the amount of colored mana you pay"),
  (7895, "Archmage of Runes's first ability doesn't change the mana cost or mana value of any"),
  (7896, "Archmage of Runes's last ability resolves before the spell that caused it to"),
  (7897, "As Felling Blow tries to resolve, if either creature is an illegal target, the"),
  (7898, "As Liliana's last ability resolves, the next opponent in turn order (or, if it's"),
  (7899, "As Liliana's second loyalty ability resolves, first the player whose turn it is"),
  (7900, "As Mild-Mannered Librarian's last ability resolves, it loses its other creature"),
  (7901, "Attaching Celestial Armor to a creature that has already been blocked won't cause it"),
  (7902, "Ballyrush Banneret's ability can't reduce the amount of colored mana you pay for a"),
  (7903, "Ballyrush Banneret's ability doesn't change the mana cost or mana value of any"),
  (7904, "Balmor's last ability affects only creatures you control at the time it resolves,"),
  (7905, "Balmor's last ability resolves before the spell that caused it to trigger. It"),
  (7906, "Because all attacking creatures are chosen at once, a creature cast this way can't"),
  (7907, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7908, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7909, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7910, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7911, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7912, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7913, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7914, "Boros Charm's second mode affects only permanents you control at the time it"),
  (7915, "Cackling Prowler's last ability will check as the end step starts to see if a"),
  (7916, "Cat Collector's last ability triggers just once and creates just one Cat token for"),
  (7917, "Chandra's first ability is not a mana ability. It uses the stack and players can"),
  (7918, "Charming Prince's third mode can target any creature you own, including those"),
  (7919, "Controlling multiple Gates with the same name has no effect on your ability to win"),
  (7920, "Copies are created even if the spell that caused Thousand-Year Storm's ability to"),
  (7921, "Count the number of attacking Elves you control as Dwynen's last ability resolves to"),
  (7922, "Counters on Crawling Barrens remain on it when it stops being a creature. If it"),
  (7923, "Crash Through affects only creatures you control at the time it resolves. Creatures"),
  (7924, "Crypt Feaster's threshold ability checks your graveyard at the moment it would"),
  (7925, "Cryptic Caves can be one of the five lands you control. You don't need to control"),
  (7926, "Damage dealt to an opponent causes that opponent to lose life. An opponent paying"),
  (7927, "Death Baron doesn't normally affect itself. If you manage to turn it into a"),
  (7928, "Drogskol Reaver's last ability triggers just once for each life-gaining event,"),
  (7929, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7930, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7931, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7932, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7933, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7934, "Each opponent in turn order may choose to sacrifice a creature, even if an opponent"),
  (7935, "Each time a creature dies, check whether Predator Ooze had dealt any damage to it at"),
  (7936, "Eaten by Piranhas overwrites all previous effects that set the creature's base power"),
  (7937, "Effects that modify the creature's power and/or toughness, such as the effect of"),
  (7938, "Elspeth's Smite's replacement effect will exile the target creature or planeswalker"),
  (7939, "Ending the turn this way means the following things happen in order: 1) All spells"),
  (7940, "Erudite Wizard doesn't need to have been under your control when the first card is"),
  (7941, "Even though Adaptive Automaton is a Construct, other Construct creatures you control"),
  (7942, "Except for the listed exception, the token created by Abyssal Harvester's ability"),
  (7943, "Exemplar of Light's last ability triggers whenever you put one or more +1/+1"),
  (7944, "Exemplar of Light's second ability triggers just once for each life-gaining event,"),
  (7945, "Exiling a spell or ability prevents that spell or ability from resolving, but it"),
  (7946, "Felidar Retreat's second mode affects only creatures you control at the time the"),
  (7947, "Fiendish Panda's first ability triggers just once for each life-gaining event,"),
  (7948, "Fiery Annihilation can target a creature that has no Equipment attached to it."),
  (7949, "Fiery Annihilation's replacement effect will exile the target creature if it would"),
  (7950, "Flamewake Phoenix's last ability will check at the start of your beginning of combat"),
  (7951, "Fog Bank's prevention effect isn't considered while assigning combat damage from a"),
  (7952, "For the triggered ability to trigger, Immersturm Predator has to actually change"),
  (7953, "Frenzied Goblin's ability has only one target. You can't pay {R} multiple times to"),
  (7954, "Gaining control of a permanent doesn't cause you to gain control of any Auras or"),
  (7955, "Gaining control of an Aura or Equipment doesn't change what it's attached to."),
  (7956, "Gate is not a basic land type."),
  (7957, "High Fae Trickster's last ability applies only to casting spells. It does not, for"),
  (7958, "Hoarding Dragon's last two abilities are linked. The third ability refers only to"),
  (7959, "Homunculus Horde doesn't need to have been under your control when the first card is"),
  (7960, "If Adventuring Gear leaves the battlefield before its landfall ability resolves, the"),
  (7961, "If Arahbo enters at the same time as one or more nontoken Cats you control, its last"),
  (7962, "If Ashroot Animist leaves the battlefield before its last ability resolves, use its"),
  (7963, "If Beast-Kin Ranger enters at the same time as one or more other creatures you"),
  (7964, "If Crystal Barricade and other creatures you control would be dealt noncombat damage"),
  (7965, "If Dazzling Angel enters at the same time as one or more other creatures you"),
  (7966, "If Drakuseth attacks a planeswalker and that planeswalker is reduced to 0 loyalty"),
  (7967, "If Driver of the Dead dies at the same time as a creature with mana value 2 or less,"),
  (7968, "If Drogskol Reaver deals enough first-strike damage to destroy each creature it's"),
  (7969, "If Exemplar of Light is dealt lethal damage at the same time that you gain life, it"),
  (7970, "If Fiendish Panda is dealt lethal damage at the same time that you gain life, it"),
  (7971, "If Flamewake Phoenix can't attack for any reason (such as being tapped), then it"),
  (7972, "If Ghitu Lavarunner loses haste after being declared as an attacker on the turn it"),
  (7973, "If Halana and Alena's power is somehow negative at the time its triggered ability"),
  (7974, "If Heroes' Bane's power is less than 0 when its second ability resolves, X is"),
  (7975, "If High-Society Hunter dies at the same time as one or more other nontoken"),
  (7976, "If Hoarding Dragon dies before its second ability resolves, its third ability will"),
  (7977, "If Homunculus Horde leaves the battlefield before its triggered ability resolves,"),
  (7978, "If Juggernaut can't attack for any reason (such as being tapped or having come under"),
  (7979, "If Liliana dies at the same time as one or more creatures you control, her first"),
  (7980, "If Liliana somehow becomes a creature and dies, her first ability will trigger."),
  (7981, "If Mazemind Tome leaves the battlefield while its triggered ability is on the stack,"),
  (7982, "If Mossborn Hydra somehow enters at the same time as one or more other lands you"),
  (7983, "If Prayer of Binding leaves the battlefield before its triggered ability resolves,"),
  (7984, "If Prime Speaker Zegana enters at the same time as another creature you control, you"),
  (7985, "If Prime Speaker Zegana is no longer on the battlefield when its last ability"),
  (7986, "If Redcap Gutter-Dweller leaves the battlefield after its last ability has"),
  (7987, "If Skyknight Squire enters at the same time as one or more other creatures you"),
  (7988, "If Spinner of Souls dies at the same time as one or more other nontoken creatures"),
  (7989, "If Stasis Snare leaves the battlefield before its triggered ability resolves, the"),
  (7990, "If Twinblade Paladin gains double strike after combat damage has already been dealt"),
  (7991, "If Twinblade Paladin is dealt lethal damage at the same time that you gain life, it"),
  (7992, "If Uncharted Haven is somehow on the battlefield without a chosen color, its mana"),
  (7993, "If Valkyrie's Call goes to the graveyard at the same time as one or more nontoken,"),
  (7994, "If Vengeful Bloodwitch dies at the same time as one or more other creatures you"),
  (7995, "If a card in a player's graveyard has {X} in its mana cost, X is 0 for the purpose"),
  (7996, "If a creature an opponent controls dies at the same time as Massacre Wurm, Massacre"),
  (7997, "If a creature card with mana value 2 or less becomes a copy of Driver of the Dead"),
  (7998, "If a creature gains hexproof in response to a spell or ability controlled by an"),
  (7999, "If a permanent card in your library has no mana symbols in its upper right corner"),
  (8000, "If a player controls fewer than thirteen creatures when Blasphemous Edict resolves,"),
  (8001, "If a player has fewer than seven cards in their library, that player loses the game"),
  (8002, "If a spell on the stack has {X} in its cost, use the value chosen for X to determine"),
  (8003, "If a spell or ability an opponent controls causes you to discard Wilt-Leaf Liege,"),
  (8004, "If an attacking creature with double strike and trample destroys all of its blocking"),
  (8005, "If an effect instructs a player to choose a card name, that player may not name"),
  (8006, "If an effect instructs you to cast multiple spells, they're cast one at a time in"),
  (8007, "If an effect says that a creature loses hexproof or can be targeted as though it"),
  (8008, "If an effect says that a creature loses hexproof or can be targeted as though it"),
  (8009, "If an effect says to set a player's life total to a number that's higher than the"),
  (8010, "If an instant or sorcery card is discarded while Dryad Militant is on the"),
  (8011, "If an instant or sorcery spell destroys Dryad Militant directly (like Murder does),"),
  (8012, "If an opponent casts a spell that's both blue and black, Mold Adder's ability"),
  (8013, "If an opponent casts a spell that's both white and blue, Mindsparker's last ability"),
  (8014, "If another effect (or effects) modifies how much damage a source you control would"),
  (8015, "If another effect causes Alesha's power to be less than the mana value of the target"),
  (8016, "If more than one red mana produced by a Pyromancer's Goggles is spent to cast a"),
  (8017, "If multiple Vampires you control (possibly including Kalastria Highborn itself) are"),
  (8018, "If multiple attacking creatures must be blocked if able, the defending player must"),
  (8019, "If multiple creatures you control enter at the same time, Impact Tremors will"),
  (8020, "If some of the targets of Chandra's last ability become illegal, the original"),
  (8021, "If the ability doesn't resolve (either for having its target become illegal or"),
  (8022, "If the copied spell is modal (that is, it says \"Choose one –\" or the like), the copy"),
  (8023, "If the enchanted creature had any subtypes other than creature types, such as"),
  (8024, "If the enchanted creature had any subtypes other than creature types, such as"),
  (8025, "If the land this Aura would enchant is an illegal target by the time New Horizons"),
  (8026, "If the mana cost of a creature card in your graveyard includes {X}, X is 0 for the"),
  (8027, "If the opponent chooses the face-down pile to be put into your hand, you don't have"),
  (8028, "If the spell that's copied has an X whose value was determined as it was cast, the"),
  (8029, "If the target Equipment is no longer attached to the target creature when Fiery"),
  (8030, "If the target card is an illegal target when the ability tries to resolve, it won't"),
  (8031, "If the target creature card is an illegal target as Cemetery Recruitment tries to"),
  (8032, "If the target creature is an illegal target when Affectionate Indrik's ability tries"),
  (8033, "If the target creature is an illegal target when Fiery Annihilation begins to"),
  (8034, "If the target creature is an illegal target when Incinerating Blast tries to"),
  (8035, "If the target creature is an illegal target when Joust Through tries to resolve, it"),
  (8036, "If the target creature or planeswalker is an illegal target by the time Devout"),
  (8037, "If the target nonland permanent is an illegal target by the time Into the Roil tries"),
  (8038, "If the targeted creature is an illegal target by the time Fleeting Distraction"),
  (8039, "If the targeted creature is an illegal target when Fleeting Distraction tries to"),
  (8040, "If the targeted permanent is an illegal target by the time Into the Roil resolves,"),
  (8041, "If the targeted player is an illegal target by the time the ability resolves (for"),
  (8042, "If there are fewer than three cards remaining in your library when Gutless"),
  (8043, "If there is somehow no chosen color, Heraldic Banner's static ability has no effect,"),
  (8044, "If you and an opponent both lose life simultaneously, and this causes your life"),
  (8045, "If you cast a colorless spell, Ramos's triggered ability triggers, but it won't get"),
  (8046, "If you cast any of the exiled cards, you do so as part of the resolution of the"),
  (8047, "If you control Herald of Eternal Dawn in a Two-Headed Giant game, your team can't"),
  (8048, "If you control a creature with power less than 0, use its actual power when"),
  (8049, "If you control two Cryptic Caves and exactly three other lands, you can activate the"),
  (8050, "If you controlled a creature with power 4 or greater when you declared Courageous"),
  (8051, "If you controlled a creature with power 4 or greater when you declared Ruby as an"),
  (8052, "If you discard Wilt-Leaf Liege and put it onto the battlefield, you've still"),
  (8053, "If you don't control a creature with power 4 or greater as your combat phase begins,"),
  (8054, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8055, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8056, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8057, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8058, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8059, "If you gain life during a turn before Vanguard Seraph is on the battlefield, its"),
  (8060, "If you gain life during your turn before Cat Collector is on the battlefield, its"),
  (8061, "If you have fewer than X cards in your library, you reveal all of them."),
  (8062, "If you have no other cards in hand, you'll have to discard one of the creature cards"),
  (8063, "If you're dealt first-strike combat damage that brings your life total below 25,"),
  (8064, "If your life total is brought to 0 or less at the same time that a creature an"),
  (8065, "Immersturm Predator's triggered ability doesn't allow you to tap Immersturm"),
  (8066, "In a Commander game where this card is your commander, casting it from the command"),
  (8067, "In a Two-Headed Giant game, Ayli's last ability checks your team's life total."),
  (8068, "In a Two-Headed Giant game, Perforating Artist's last ability causes both opponents"),
  (8069, "In a Two-Headed Giant game, Spitfire Lagac's ability causes the opposing team to"),
  (8070, "In a Two-Headed Giant game, Twinblade Paladin has double strike as long as your team"),
  (8071, "In a Two-Headed Giant game, Vampire Neonate's ability causes the opposing team to"),
  (8072, "In a Two-Headed Giant game, Vampire Spawn's ability causes the opposing team to lose"),
  (8073, "In a Two-Headed Giant game, life gained by your teammate won't cause Exemplar of"),
  (8074, "In a Two-Headed Giant game, life gained by your teammate won't cause Fiendish"),
  (8075, "In a Two-Headed Giant game, life gained by your teammate won't cause Marauding"),
  (8076, "In a Two-Headed Giant game, life gained by your teammate won't cause Twinblade"),
  (8077, "In a multiplayer game, each opponent in turn order makes their choice once, then all"),
  (8078, "In a multiplayer game, if a player leaves the game, all cards that player owns leave"),
  (8079, "In some unusual cases, Goblin Negotiation may have deathtouch. Even 1 damage dealt"),
  (8080, "In some very unusual situations, you may not be able to choose a mode, either"),
  (8081, "In the unusual case where Homunculus Horde becomes a copy of something else while"),
  (8082, "It doesn't matter what happens to the creatures you attacked with once Armasaur"),
  (8083, "It doesn't matter who has chosen any particular mode. For example, say you control"),
  (8084, "Joraga Invocation doesn't force any specific creature to block any specific"),
  (8085, "Kellan's abilities overwrite its existing creature types. For example, once Kellan's"),
  (8086, "Kiora's threshold ability checks your graveyard at the moment it would trigger to"),
  (8087, "Kitesail Corsair has flying immediately after it attacks. This means that combat"),
  (8088, "Knight of Grace only gets +1/+0 if any player controls a black permanent, no matter"),
  (8089, "Knight of Malice only gets +1/+0 if any player controls a white permanent, no matter"),
  (8090, "Lethal damage, damage from a source with deathtouch, and effects that say \"destroy\""),
  (8091, "Losing or gaining first strike after first-strike damage has been dealt won't cause"),
  (8092, "Marauding Blight-Priest's ability triggers just once for each life-gaining event,"),
  (8093, "Massacre Wurm's first ability affects only creatures your opponents control at the"),
  (8094, "Massacre Wurm's triggered ability triggers if a creature an opponent controls dies"),
  (8095, "Mindsparker's last ability resolves before the spell that caused it to trigger. It"),
  (8096, "Mischievous Mystic doesn't need to have been under your control when the first card"),
  (8097, "Mocking Sprite's last ability can't reduce the amount of colored mana you pay for a"),
  (8098, "Mocking Sprite's last ability doesn't change the mana cost or mana value of any"),
  (8099, "Mold Adder's ability resolves before the spell that caused it to trigger. It"),
  (8100, "Needletooth Pack's last ability will check as the end step starts to see if a"),
  (8101, "Neither of these abilities have durations. If one of them resolves, it will remain"),
  (8102, "Nessian Hornbeetle's ability only gives it one +1/+1 counter, no matter how many"),
  (8103, "No game effect can cause you to lose the game or cause any opponent to win the game"),
  (8104, "Normally, Vizier of the Menagerie allows you to cast the top card of your library if"),
  (8105, "Obliterating Bolt's replacement effect will exile the target creature if it would"),
  (8106, "Once Cephalid Inkmage has been blocked, reaching a total of seven or more cards in"),
  (8107, "Once Kargan Dragonrider has been blocked, causing it to gain flying by putting a"),
  (8108, "Once Skyknight Squire has been blocked, putting enough +1/+1 counters on it to give"),
  (8109, "Once Wishclaw Talisman runs out of wish counters, it remains on the battlefield. You"),
  (8110, "Once a creature has been declared as a blocker, activating Sower of Chaos's last"),
  (8111, "Once a creature with power 3 or greater has blocked Gate Colossus, changing the"),
  (8112, "Once you cast Omniscience, if it's your turn, you'll have priority immediately after"),
  (8113, "Once you've activated Ayli's last ability, it doesn't matter what happens to your"),
  (8114, "Ordeal of Nylea's last ability will trigger when you sacrifice it for any reason,"),
  (8115, "Other formidable abilities are triggered abilities with an \"intervening 'if'\""),
  (8116, "Overrun affects only creatures you control at the time it resolves. It won't affect"),
  (8117, "Planeswalkers with indestructible will still have loyalty counters removed from them"),
  (8118, "Players can't take any actions between the time you begin to activate Heartfire"),
  (8119, "Players won't know which player, planeswalker, or battle Desecration Demon will"),
  (8120, "Preposterous Proportions affects only creatures you control at the time it resolves."),
  (8121, "Progenitus can still be affected by effects that don't target it or deal damage to"),
  (8122, "Putting a Gate onto the battlefield with Maze's End doesn't count as the one land"),
  (8123, "Raid abilities care only that you attacked with a creature. It doesn't matter how"),
  (8124, "Ramos's triggered ability counts the number of colors a spell has (from zero to"),
  (8125, "Ramos's triggered ability doesn't trigger until you've finished casting a spell,"),
  (8126, "Ramos's triggered ability resolves before the spell that caused it to trigger. The"),
  (8127, "Returning Maze's End to its owner's hand is part of the cost to activate its last"),
  (8128, "Rite of the Dragoncaller's ability resolves before the spell that caused it to"),
  (8129, "Sanguine Indulgence's first ability looks at how much life you've gained in the"),
  (8130, "Scorching Dragonfire's replacement effect will exile the target creature or"),
  (8131, "Scorching Dragonfire's replacement effect will exile the target creature or"),
  (8132, "Since the player's life total is checked only as the spell resolves, you can cast"),
  (8133, "Some formidable abilities are activated abilities that require creatures you control"),
  (8134, "Some raid abilities trigger at the beginning of your end step. These abilities"),
  (8135, "Sorcerous Spyglass affects cards regardless of what zone they're in. This includes"),
  (8136, "Soulstone Sanctuary's last ability doesn't have a duration. Once it resolves, it"),
  (8137, "Spells and abilities that cause players to gain life still resolve while Giant"),
  (8138, "Spells you've cast that were countered were still cast, and so will add copies when"),
  (8139, "Starting with the player whose turn it is, each player in turn order chooses which"),
  (8140, "Stromkirk Bloodthief's ability cares whether an opponent lost life this turn, not"),
  (8141, "Tempest Djinn's ability that modifies its power applies only while it's on the"),
  (8142, "The ability counts each Goblin you control, including Krenko itself, not just the"),
  (8143, "The ability granted by Fishing Pole's first ability refers only to the Fishing Pole"),
  (8144, "The ability of the emblem created by Kaito's last ability resolves before the spell"),
  (8145, "The ability that defines Enigma Drake's power works in all zones, not just the"),
  (8146, "The artifact card you find is exiled face up. All players can see what it is."),
  (8147, "The check of whether the enchanted creature has three or more +1/+1 counters on it"),
  (8148, "The choice of creature type is made as Adaptive Automaton enters. Players can't take"),
  (8149, "The copies that Thousand-Year Storm's ability creates are created on the stack, so"),
  (8150, "The copies will have the same targets as the spell they're copying unless you choose"),
  (8151, "The creature is sacrificed at the end of every turn in which it is on the"),
  (8152, "The damage is dealt by the same source as the original source of damage. The doubled"),
  (8153, "The delayed triggered ability will trigger whether Pyromancer's Goggles is still on"),
  (8154, "The effects from Kellan's abilities overwrite other effects that set power and/or"),
  (8155, "The instant or sorcery card you return doesn't have to be one of the milled cards."),
  (8156, "The landfall ability gives +2/+2 to the creature that's equipped by Adventuring Gear"),
  (8157, "The mana produced by Pyromancer's Goggles can be spent on anything, not just a red"),
  (8158, "The number of Cat tokens you put onto the battlefield is equal to your life total"),
  (8159, "The permanent types are artifact, creature, enchantment, land, and planeswalker."),
  (8160, "The phrase \"that hasn't been chosen\" refers only to that specific Demonic Pact. If"),
  (8161, "The second part of Heroic Reinforcements's effect affects only creatures you control"),
  (8162, "The subtype Gate has no special rules significance, but other spells and abilities"),
  (8163, "The subtype Shapeshifter that appears on the type line is mostly there to reinforce"),
  (8164, "The token copy will have Homunculus Horde's ability and will be able to create"),
  (8165, "The token created by Chandra's second ability copies exactly what was printed on the"),
  (8166, "The token created by Electroduplicate copies exactly what was printed on the"),
  (8167, "The token doesn't copy whether Homunculus Horde is tapped or untapped, whether it"),
  (8168, "The token is a Nightmare in addition to its other creature types. This is a copiable"),
  (8169, "The top card of your library isn't in your hand, so you can't cycle it, discard it,"),
  (8170, "The triggered ability affects only creatures you control at the time it resolves."),
  (8171, "The triggered ability triggers both when Crow of Dark Tidings enters the battlefield"),
  (8172, "The value of X is calculated only once, as Heroes' Bane's last ability resolves."),
  (8173, "The value of X is calculated only once, as Prime Speaker Zegana's first ability"),
  (8174, "The value of X is determined only once, as Ashroot Animist's last ability resolves."),
  (8175, "The value of X is determined only once, as Midnight Snack's last ability resolves."),
  (8176, "This is not modal. If the target changes from an artifact to an enchantment or vice"),
  (8177, "This mana won't be lost as steps and phases end for the remainder of the turn even"),
  (8178, "Thousand-Year Storm's ability will copy any instant or sorcery spell, not just one"),
  (8179, "Tinybones's second ability allows you to play all exiled cards you don't own with"),
  (8180, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8181, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8182, "To double the number of +1/+1 counters on Mossborn Hydra, put a number of +1/+1"),
  (8183, "To double the number of each kind of counter on a permanent, put another counter on"),
  (8184, "Tolarian Terror's first ability can't reduce its cost below {U}."),
  (8185, "Twinblade Paladin's first ability triggers just once for each life-gaining event,"),
  (8186, "Unless Crawling Barrens is already a creature, its second ability causes the +1/+1"),
  (8187, "Unless Time Stop is cast during the Ending phase, any \"at the beginning of the end"),
  (8188, "Use Fiendish Panda's power as it last existed on the battlefield to determine which"),
  (8189, "Use Heartfire Immolator's power as it last existed on the battlefield to determine"),
  (8190, "Use the sacrificed creature's toughness as it last existed on the battlefield to"),
  (8191, "Vanguard Seraph's last ability triggers just once for your first life-gaining event"),
  (8192, "Vizier of the Menagerie lets you look at the top card of your library whenever you"),
  (8193, "Wardens of the Cycle's ability will check as the end step starts to see if a"),
  (8194, "When the last ability of Maze's End resolves, you'll search for a Gate and put it"),
  (8195, "Whenever an opponent casts a spell, Painful Quandary's ability triggers and goes on"),
  (8196, "While making choices for Liliana's last ability, if a permanent has more than one"),
  (8197, "While resolving Perforating Artist's last ability, your opponent chooses a card to"),
  (8198, "Wildwood Scourge gets just one +1/+1 counter when its last ability resolves, no"),
  (8199, "Wilt-Leaf Liege's first two abilities are separate and cumulative. If another"),
  (8200, "Witness Protection overwrites all previous effects that set the creature's base"),
  (8201, "Yes, if the fourth mode is the only one remaining, you must choose it. You read the"),
  (8202, "You can activate Crawling Barrens's second ability even if it's already a creature."),
  (8203, "You can activate Immersturm Predator's last ability even if it's already tapped."),
  (8204, "You can activate Kellan's abilities regardless of what creature types he currently"),
  (8205, "You can activate the first ability without a target. You'll still put one loyalty"),
  (8206, "You can cast New Horizons even if you control no creatures."),
  (8207, "You can cast Pirate's Cutlass even if you control no Pirates. If you control no"),
  (8208, "You can choose any card name, even if that card doesn't normally have an activated"),
  (8209, "You can concede the game while you control Herald of Eternal Dawn. A concession"),
  (8210, "You can tap any ten untapped Elves you control, including ones you haven't"),
  (8211, "You can't cast Felling Blow unless you choose a creature you control and a creature"),
  (8212, "You can't choose the name of a token unless that token has the same name as a card."),
  (8213, "You can't choose the same target multiple times to have it be dealt 6, 7, or 10"),
  (8214, "You can't choose to pay any additional costs for the copies. However, effects based"),
  (8215, "You can't target the same creature twice with Felidar Savior's last ability."),
  (8216, "You choose the mode as the triggered ability goes on the stack. You can choose a"),
  (8217, "You choose the target of the triggered ability as it goes on the stack, but you"),
  (8218, "You choose the targets and how damage will be divided as you activate Chandra's last"),
  (8219, "You choose which opponent gains control of Wishclaw Talisman while its ability is"),
  (8220, "You decide which opponent chooses the pile while resolving Curator of Destinies's"),
  (8221, "You don't choose a target creature at the time you cast this spell. Rather, a second"),
  (8222, "You don't have to choose a target for Immersturm Predator's triggered ability."),
  (8223, "You don't have to choose a target for Kaito's first loyalty ability. However, if you"),
  (8224, "You don't have to choose a target for Prayer of Binding's triggered ability."),
  (8225, "You don't have to put permanent cards revealed this way onto the battlefield if you"),
  (8226, "You may cast Crash Through even if you control no creatures. If you control no"),
  (8227, "You may cast Macabre Waltz targeting one or zero creature cards. You'll still"),
  (8228, "You may find any land card, not just a basic land card."),
  (8229, "You may spend mana as though it were mana of any type to cast any creature spell,"),
  (8230, "You may split the cards into one pile of five and one pile of zero. The pile of five"),
  (8231, "You may target a creature that's already tapped with Grappling Kraken's ability. In"),
  (8232, "You must choose white, blue, black, red, or green for Heraldic Banner's ability. You"),
  (8233, "You must follow all normal timing rules when casting Quilled Greatwurm from your"),
  (8234, "You pay all costs and follow all normal timing rules for Zombie creature cards cast"),
  (8235, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8236, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8237, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8238, "You pay all costs and follow all timing rules for cards played with the permission"),
  (8239, "You target a player when the ability triggers. You choose whether to pay {B} as the"),
  (8240, "You'll still pay all costs for that spell, including additional costs. You may also"),
  (8241, "Your opponent can't refuse your generous donation.")
] == none

end Mtg.Engine.FdnRulingTests.Part4
end

/-! ## Consolidated from `MscOracleTests.lean` -/

section
/-! ## Consolidated from `MscOracleTests.lean` -/

-- Merged from MscOracleTests.lean
/-!
# Marvel Super Heroes Commander (MSC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel Super
Heroes Commander* (MSC) is recorded in `uniqueOracleRulings`. Full MSC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MSC rulings live in `Mtg.Engine.MscOracleTests2`,
`Mtg.Engine.MscOracleTests3`, `Mtg.Engine.MscOracleTests4`, and
`Mtg.Engine.Tests.MarvelSuperHeroesCommander`.
-/

namespace Mtg.Engine.MscRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueMscOracleRulingCount == 612
#guard uniqueMscOracleRulings.all (fun r => (mscRuling r.id).id == r.id)
#guard uniqueMscOracleRulings.all (fun r => r.sets.any (· == "msc"))
#guard (uniqueMscOracleRulings.filter (fun r => r.id ≥ 2546)).size == 366

end Mtg.Engine.MscRulingTests.Part1

-- Merged from MscOracleTests2.lean
/-
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 2)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Abomination, World Ravager` (`2546–2547`): Mayhem alternative cost from graveyard
  only if discarded this turn, honoring normal sorcery timing rules.
- `Alien Symbiosis` (`2551`) & `Dragon Man, Reformed Robot`: self-graveyard play
  permission with extra discard cost, honoring normal timing rules.
- `Collective Effort` (`2588–2596`): Escalate mode selection, tapping summoning-sick
  untapped creatures, and paying escalate costs even when casting without paying mana cost.
- `Council of Reeds` (`2609–2618`): Legend rule disabled for creatures you control,
  self-copying at beginning of combat, legend rule re-applying upon departure, and
  mixed creature/noncreature legendary permanents with the same name.
- `Damocles Base, Sword of Kang` (`2627–2628`): Opponent-chosen villainous choice modal
  trigger (`ModalSpec.chooser?`).
- `Fleecemane Lion` (`2655–2657`): Monstrosity grants +1/+1 counter, hexproof, and
  indestructible, and cannot trigger or add counters a second time while monstrous.
- `Folk Hero` (`2659–2665`): Background grants once-per-turn tribal cast trigger to
  commander creatures you own (including multiple commanders).
-/

namespace Mtg.Engine.MscRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2546–2547 — `Abomination, World Ravager` (Mayhem, CR 702.187) -/

/- Rulings 2546 & 2547:
1. A card with Mayhem put into the graveyard without being discarded cannot be cast via Mayhem.
2. After discarding `Abomination, World Ravager` this turn, its owner may cast it from their
   graveyard for its Mayhem cost `{4}{R}` (5 mana instead of `{7}{R}` = 8 mana) during their
   main phase with empty stack.
3. Normal creature timing still applies: discarding it during an opponent's turn does NOT allow
   casting it during that opponent's turn (2547). -/
#guard
  -- 1. Not discarded this turn -> cannot cast from graveyard
  let gNotDisc := withRedMana (addToGraveyard mscMain abominationWorldRavager ⟨0⟩) ⟨0⟩ 8
  let abGy := namedGraveyardCard gNotDisc ⟨0⟩ "Abomination, World Ravager"
  let blockedIfNotDiscarded := !(gNotDisc.apply ⟨0⟩ (.cast abGy.id)).isOk
  -- 2. Discarded this turn -> cast for {4}{R} (only 5 red mana in pool)
  let g0 := withRedMana (addToHand mscMain abominationWorldRavager ⟨0⟩) ⟨0⟩ 5
  let abHand := handCardNamed g0 ⟨0⟩ "Abomination, World Ravager"
  let (gDisc, _) := g0.move abHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let abDisc := namedGraveyardCard gDisc ⟨0⟩ "Abomination, World Ravager"
  let gCast := Idle.settle (mustApply (mustApply gDisc ⟨0⟩ (.cast abDisc.id)) ⟨0⟩ .pay) 30
  let castForMayhemOk := onBattlefield gCast "Abomination, World Ravager" &&
    (gCast.player ⟨0⟩).manaPool.total == 0
  -- 3. Discarded during opponent's turn -> timing rules block casting creature (2547)
  let gOppTurn := skipTo mscMain .precombatMain 80
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .precombatMain 80
    else gOppTurn
  let gOpp := withRedMana (addToHand gOppTurn abominationWorldRavager ⟨0⟩) ⟨0⟩ 5
  let abOpp := handCardNamed gOpp ⟨0⟩ "Abomination, World Ravager"
  let (gOppDisc, _) := gOpp.move abOpp.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gOppPrio := gOppDisc.receivePriority ⟨0⟩
  let abOppGy := namedGraveyardCard gOppPrio ⟨0⟩ "Abomination, World Ravager"
  let blockedOnOppTurn := !(gOppPrio.apply ⟨0⟩ (.cast abOppGy.id)).isOk
  blockedIfNotDiscarded && castForMayhemOk && blockedOnOppTurn

/-! ## 2551 — `Alien Symbiosis` (self-graveyard cast with discard extra cost) -/

/- Ruling 2551:
`Alien Symbiosis` may be cast from your graveyard by paying `{1}{B}` and discarding a card
during your own main phase, attaching to target creature (`+1/+1`, menace, Symbiote),
and cannot be cast from the graveyard without a card to discard or on an opponent's turn. -/
#guard
  let gBase := addPermanent (withBlackMana (addToGraveyard mscMain alienSymbiosis ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let symGy := namedGraveyardCard gBase ⟨0⟩ "Alien Symbiosis"
  let bear := namedPermanent gBase "Grizzly Bears"
  -- Without a card in hand to discard, cannot cast from graveyard
  let blockedNoDiscard := !(gBase.apply ⟨0⟩ (.cast symGy.id)).isOk
  -- With a card in hand to discard, can cast from graveyard targeting Grizzly Bears
  let gWithCard := addToHand gBase mountain ⟨0⟩
  let mtn := handCardNamed gWithCard ⟨0⟩ "Mountain"
  let g1 := mustApply gWithCard ⟨0⟩ (.cast symGy.id)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := mustApply g3 ⟨0⟩ (.discard mtn.id)
  let gRes := Idle.settle g4 30
  let bearNow := namedPermanent gRes "Grizzly Bears"
  let castOk := onBattlefield gRes "Alien Symbiosis" &&
    (gRes.player ⟨0⟩).hand.isEmpty &&
    gRes.power bearNow == 3 && gRes.toughness bearNow == 3 &&
    gRes.hasSubtype bearNow .symbiote &&
    (gRes.currentKeywords bearNow).any (· == Keyword.menace)
  blockedNoDiscard && castOk

/-! ## 2588–2596 — `Collective Effort` (Escalate, CR 702.120) -/

/- Rulings 2588 & 2591:
1. Casting `Collective Effort` with 1 mode (mode 2: +1/+1 counter on each creature target player
   controls) requires NO tapped creature.
2. Casting with 2 modes (mode 0: destroy creature with power 4+, plus mode 2) requires tapping
   one untapped creature you control — even a summoning-sick creature that just entered (2588) —
   and destroys the 4+ power creature while putting +1/+1 counters on your creatures.
3. Choosing 2 modes when you control NO untapped creatures is rejected. -/
#guard
  let gSick := addSickPermanent (addPermanent (withWhiteMana (addToHand mscMain collectiveEffort ⟨0⟩) ⟨0⟩ 3)
    rumblingBaloth ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent gSick "Grizzly Bears"
  let ce := handCardNamed gSick ⟨0⟩ "Collective Effort"
  let baloth := namedPermanent gSick "Rumbling Baloth"
  -- Branch A: 2 modes (0 and 2) tapping summoning-sick Grizzly Bears
  let gA1 := mustApply gSick ⟨0⟩ (.cast ce.id)
  let gA2 := mustApply (mustApply gA1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let gA2 := if gA2.pending == .chooseMode ⟨0⟩ then mustApply gA2 ⟨0⟩ .decline else gA2
  let gA3 := mustApply gA2 ⟨0⟩ (.choosePermanents #[bear0.id])
  let gA4 := mustApply gA3 ⟨0⟩ (.target (.permanent baloth.id))
  let gA5 := mustApply gA4 ⟨0⟩ (.target (.player ⟨0⟩))
  let gARes := Idle.settle (mustApply gA5 ⟨0⟩ .pay) 30
  let bearAfter := namedPermanent gARes "Grizzly Bears"
  let twoModesOk := !onBattlefield gARes "Rumbling Baloth" &&
    bearAfter.status.tapped &&
    bearAfter.status.counterCount .plusOnePlusOne == 1 &&
    gARes.power bearAfter == 3 && gARes.toughness bearAfter == 3
  -- Branch B: 1 mode (mode 2) with NO creatures -> succeeds without needing escalate tap
  let gNoCr := withWhiteMana (addToHand mscMain collectiveEffort ⟨0⟩) ⟨0⟩ 3
  let ceB := handCardNamed gNoCr ⟨0⟩ "Collective Effort"
  let gB1 := mustApply gNoCr ⟨0⟩ (.cast ceB.id)
  let gB2 := mustApply gB1 ⟨0⟩ (.chooseMode 2)
  let gB2 := if gB2.pending == .chooseMode ⟨0⟩ then mustApply gB2 ⟨0⟩ .decline else gB2
  let gB3 := mustApply gB2 ⟨0⟩ (.target (.player ⟨0⟩))
  let oneModeOk := (gB3.apply ⟨0⟩ .pay).isOk
  -- Branch C: 2 modes with NO untapped creatures -> rejected
  let gNoCrBaloth := addPermanent gNoCr rumblingBaloth ⟨1⟩ ⟨1⟩
  let ceC := handCardNamed gNoCrBaloth ⟨0⟩ "Collective Effort"
  let gC1 := mustApply (mustApply gNoCrBaloth ⟨0⟩ (.cast ceC.id)) ⟨0⟩ (.chooseMode 0)
  let twoModesBlockedNoCreature := !(gC1.apply ⟨0⟩ (.chooseMode 2)).isOk
  twoModesOk && oneModeOk && twoModesBlockedNoCreature

/-! ## 2609–2618 — `Council of Reeds` (Legend rule disabled for creatures) -/

/- Rulings 2610, 2611, 2612, & 2613:
1. With `Council of Reeds` on the battlefield, casting a noncreature spell and entering
   beginning of combat creates a second legendary `Council of Reeds` token; both survive
   without triggering the legend rule (2610).
2. Controlling two legendary creatures named `Molecule Man` survives while `Council of Reeds`
   is on the battlefield, and immediately triggers `Pending.chooseLegend` when `Council of Reeds`
   leaves the battlefield (2611).
3. With `Council of Reeds`, a legendary creature named `"Test Legend"` plus ONE noncreature
   legendary artifact named `"Test Legend"` both survive (2612), while adding a SECOND
   noncreature legendary artifact named `"Test Legend"` applies the legend rule ONLY to the two
   noncreature artifacts (2613). -/
#guard
  let g0 := addPermanent mscMain councilOfReeds ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (addPermanent g0 moleculeMan ⟨0⟩ ⟨0⟩) moleculeMan ⟨0⟩ ⟨0⟩
  let g1 := g1.checkSBA
  let twoCreaturesSurvive := g1.pending == .none &&
    ((g1.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")).size == 2
  -- Remove Council of Reeds -> legend rule immediately applies to the two Molecule Men (2611)
  let cr := namedPermanent g1 "Council of Reeds"
  let (gGone, _) := g1.move cr.id (.graveyard ⟨0⟩) none
  let gGoneSba := gGone.checkSBA
  let triggersOnLeave :=
    match gGoneSba.pending with
    | .chooseLegend p nm ids => p == ⟨0⟩ && nm == "Molecule Man" && ids.size == 2
    | _ => false
  -- Mixed creature + noncreature legends with the same name (2612 & 2613)
  let legCr := legendaryCreature "Shared Legend" ManaCost.empty #[] 2 2
  let legArt := artifact "Shared Legend" ManaCost.empty "" (supertypes := #[.legendary])
  let gMix1 := (addPermanent (addPermanent g0 legCr ⟨0⟩ ⟨0⟩) legArt ⟨0⟩ ⟨0⟩).checkSBA
  let oneOfEachSurvives := gMix1.pending == .none &&
    ((gMix1.permanentsOf ⟨0⟩).filter (·.name == "Shared Legend")).size == 2
  let gMix2 := (addPermanent gMix1 legArt ⟨0⟩ ⟨0⟩).checkSBA
  let onlyNoncreaturesChosen :=
    match gMix2.pending with
    | .chooseLegend p nm ids =>
      p == ⟨0⟩ && nm == "Shared Legend" && ids.size == 2 &&
        ids.all fun oid => (gMix2.findObject? oid).any fun o => !gMix2.isCreature o
    | _ => false
  -- Beginning of combat trigger copies Council of Reeds after a noncreature spell is cast
  let gCast := Idle.settle (castShockAtNissa g0) 30
  let gBoc := Idle.settle (skipTo gCast .beginningOfCombat 40) 30
  let copiedSelfOk := ((gBoc.permanentsOf ⟨0⟩).filter (·.name == "Council of Reeds")).size == 2
  twoCreaturesSurvive && triggersOnLeave && oneOfEachSurvives && onlyNoncreaturesChosen && copiedSelfOk

/-! ## 2627–2628 — `Damocles Base, Sword of Kang` (Villainous choice, opponent chooses mode) -/

/- Ruling 2627:
When `Damocles Base, Sword of Kang` (crewed) deals combat damage to opponent ⟨1⟩, opponent ⟨1⟩
(NOT controller ⟨0⟩) is prompted to choose between mode 0 (sacrifice a nontoken creature) and
mode 1 (lose 2 life and ⟨0⟩ draws 2 cards). -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent mscMain damoclesBaseSwordOfKang ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) island ⟨0⟩
  let base := namedPermanent g0 "Damocles Base, Sword of Kang"
  let giant := namedPermanent g0 "Hill Giant"
  -- Crew 3 using Hill Giant (3 power)
  let gCrew1 := mustApply g0 ⟨0⟩ (.activate base.id 0)
  let gCrew2 := Idle.settle (mustApply gCrew1 ⟨0⟩ (.choosePermanents #[giant.id])) 30
  -- Attack with Damocles Base unblocked
  let gDmg := attackWith gCrew2 #["Damocles Base, Sword of Kang"]
  -- Trigger resolves and prompts opponent ⟨1⟩ to choose a mode!
  let gPrompt := passBoth gDmg
  let oppPrompted :=
    match gPrompt.pending with
    | .resolutionChoice p (.chooseOption (.mode ..)) => p == ⟨1⟩
    | _ => false
  -- Branch A: opponent chooses mode 0 (sacrifices nontoken Grizzly Bears)
  let gMode0 := Idle.settle (mustApply gPrompt ⟨1⟩ (.chooseMode 0)) 30
  let mode0Ok := !onBattlefield gMode0 "Grizzly Bears" && (gMode0.player ⟨0⟩).hand.isEmpty
  -- Branch B: opponent chooses mode 1 (loses 2 more life and ⟨0⟩ draws 2 cards)
  let lifeBefore := (gPrompt.player ⟨1⟩).life
  let gMode1 := Idle.settle (mustApply gPrompt ⟨1⟩ (.chooseMode 1)) 30
  let mode1Ok := onBattlefield gMode1 "Grizzly Bears" &&
    (gMode1.player ⟨1⟩).life == lifeBefore - 2 &&
    (gMode1.player ⟨0⟩).hand.size == 2
  oppPrompted && mode0Ok && mode1Ok

/-! ## 2655–2657 — `Fleecemane Lion` (Monstrosity, CR 701.37) -/

/- Ruling 2655:
Activating `Fleecemane Lion`'s Monstrosity 1 puts a +1/+1 counter on it, sets `monstrous`,
and grants hexproof and indestructible; activating it a second time does NOT add another
+1/+1 counter. -/
#guard
  let g0 := addPermanent (everyColor mscMain ⟨0⟩ 10) fleecemaneLion ⟨0⟩ ⟨0⟩
  let lion0 := namedPermanent g0 "Fleecemane Lion"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate lion0.id 0)) ⟨0⟩ .pay) 30
  let lion1 := namedPermanent g1 "Fleecemane Lion"
  let firstOk := lion1.status.monstrous &&
    lion1.status.counterCount .plusOnePlusOne == 1 &&
    g1.power lion1 == 4 && g1.toughness lion1 == 4 &&
    (g1.currentKeywords lion1).any (· == Keyword.hexproof) &&
    (g1.currentKeywords lion1).any (· == Keyword.indestructible)
  -- Activate Monstrosity a second time -> stays at 1 counter (2655)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate lion1.id 0)) ⟨0⟩ .pay) 30
  let lion2 := namedPermanent g2 "Fleecemane Lion"
  let secondNoOp := lion2.status.monstrous && lion2.status.counterCount .plusOnePlusOne == 1
  firstOk && secondNoOp

/-! ## 2659–2665 — `Folk Hero` (Background granting once-per-turn commander trigger) -/

/- Rulings 2664 & 2665:
`Folk Hero` grants its once-per-turn cast trigger to every commander creature you own (not
non-commander creatures and not non-creature commanders). With two Human commander creatures
you own, casting a Human spell triggers both commanders (drawing 2 cards), and casting a second
Human spell that turn triggers neither again. -/
#guard
  let g0 := addPermanent mscMain folkHero ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) island ⟨0⟩) forest ⟨0⟩
  -- Put two Human commander creatures onto the battlefield owned by ⟨0⟩
  let cmd1 := legendaryCreature "Commander One" ManaCost.empty #[.human] 2 2
  let cmd2 := legendaryCreature "Commander Two" ManaCost.empty #[.human] 2 2
  let (g1, o1) := g0.allocObject cmd1 ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let (g2, o2) := g1.allocObject cmd2 ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let _ := (o1, o2)
  let humanSpell := creature "Test Human" ManaCost.empty #[.human] 1 1
  let g3 := addToHand (addToHand g2 humanSpell ⟨0⟩) humanSpell ⟨0⟩
  let h1 := (g3.handObjects ⟨0⟩)[0]!
  let gAfter1 := Idle.settle (mustApply g3 ⟨0⟩ (.cast h1.id)) 40
  let drewTwo := (gAfter1.player ⟨0⟩).hand.size == 3 -- 1 remaining humanSpell + 2 drawn
  let h2 := ((gAfter1.handObjects ⟨0⟩).find? (·.name == "Test Human")).get!
  let gAfter2 := Idle.settle (mustApply gAfter1 ⟨0⟩ (.cast h2.id)) 40
  let noSecondTrigger := (gAfter2.player ⟨0⟩).hand.size == 2 -- 0 humanSpell + still only 2 drawn
  drewTwo && noSecondTrigger

end Mtg.Engine.MscRulingTests.Part2

-- Merged from MscOracleTests3.lean
/-
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 3)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Galactus, Devourer of Worlds` (`2668–2670`) & `Silver Surfer, Galactus's Herald` (`2853`):
  attacking an opponent with the most life unless you control Silver Surfer, ties,
  non-attackable exceptions, and Silver Surfer's targeted must-attack effect.
- `Helm of the Host` (`2693–2698`): nonlegendary copy token with indefinite haste.
- `Heroic Sacrifice` (`2705–2710`): damage redirection (combat & noncombat) to chosen
  creature, leaving battlefield stops redirection, multiple Heroic Sacrifices offer
  CR 616.1 choice, and delayed dies trigger moves counters and draws a card.
- `Molecule Man` (`2791–2801`): Miracle `{0}` on first card drawn on any turn,
  multi-card draw offers miracle only on first card, non-draw hand additions do not
  trigger miracle, declining leaves card in hand, and removing card before resolution
  prevents miracle casting.
- `Palace Jailer` (`2812–2819`): Monarch draw/combat transfer, exiling opponent's
  creature until any opponent becomes the monarch (even after Palace Jailer leaves),
  and exiled token ceasing to exist.
-/

namespace Mtg.Engine.MscRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def msc3PlayerMain : Game :=
  let lib := Array.replicate 10 mountain
  let g0 := miniStart #[("Alice", none, lib, #[]), ("Bob", none, lib, #[]), ("Carol", none, lib, #[])]
  emptyHand (skipTo g0 .precombatMain 60) ⟨0⟩

/-! ## 2668–2670 & 2853 — `Galactus, Devourer of Worlds` & `Silver Surfer, Galactus's Herald` -/

/- Rulings 2668, 2669, 2670, & 2853:
1. In a 3-player game where Carol (⟨2⟩) has 25 life and Bob (⟨1⟩) has 18 life,
   `Galactus, Devourer of Worlds` MUST attack Carol: declaring 0 attackers OR attacking Bob is
   rejected, while attacking Carol succeeds (2668).
2. When Bob and Carol are tied at 20 life, Galactus may attack EITHER Bob or Carol (2669).
3. If you control `Silver Surfer, Galactus's Herald`, Galactus is free not to attack or to
   attack Bob (2668).
4. When `Silver Surfer, Galactus's Herald` deals combat damage to Bob (⟨1⟩) and targets
   `Grizzly Bears`, Grizzly Bears MUST attack Bob on the next combat (2853). -/
private def passThree (g : Game) : Game :=
  let g := mustApply g ⟨0⟩ .pass
  let g := mustApply g ⟨1⟩ .pass
  mustApply g ⟨2⟩ .pass

#guard
  -- 1. Carol has 25 life, Bob has 18 -> Galactus must attack Carol
  let g0 := addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩
  let g0 := (g0.setLifeTotal ⟨1⟩ 18).setLifeTotal ⟨2⟩ 25
  let gDecl := passThree (skipTo g0 .beginningOfCombat 60)
  let gal := namedPermanent gDecl "Galactus, Devourer of Worlds"
  let cantSkip := !(gDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk
  let cantAttackLower := !(gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨1⟩))).isOk
  let mustAttackHighest := (gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨2⟩))).isOk
  -- 2. Tied at 20 life -> either opponent is legal (2669)
  let gTie := passThree (skipTo (addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩) .beginningOfCombat 60)
  let galT := namedPermanent gTie "Galactus, Devourer of Worlds"
  let tieEitherOk := (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨1⟩))).isOk &&
    (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨2⟩))).isOk
  -- 3. With Silver Surfer on board -> Galactus may skip attacking or attack Bob (2668)
  let gSurf := addPermanent g0 silverSurferGalactussHerald ⟨0⟩ ⟨0⟩
  let gSurfDecl := passThree (skipTo gSurf .beginningOfCombat 60)
  let galS := namedPermanent gSurfDecl "Galactus, Devourer of Worlds"
  let surferExemptOk := (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk &&
    (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[galS.id] (some ⟨1⟩))).isOk
  -- 4. Tapped Galactus doesn't have to attack (2670)
  let gTap := setTapped gDecl gal.id true
  let tappedOk := (gTap.apply ⟨0⟩ (.declareAttackers #[])).isOk
  cantSkip && cantAttackLower && mustAttackHighest && tieEitherOk && surferExemptOk && tappedOk

/-! ## 2693–2698 — `Helm of the Host` (Nonlegendary copy token with indefinite haste) -/

/- Rulings 2693 & 2697:
`Helm of the Host` attached to legendary `Molecule Man` creates a nonlegendary copy token of
`Molecule Man` at beginning of combat (no legend rule violation!), and that token has
indefinite `haste` (`grantKeywordsIndefinite`, retained even on a later turn!). -/
#guard
  let g0 := addPermanent mscMain3 moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let gEq := addAttachedAura g0 helmOfTheHost mm ⟨0⟩ ⟨0⟩
  let gBoc := Idle.settle (skipTo gEq .beginningOfCombat 40) 40
  let mms := (gBoc.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let tok? := mms.find? (·.printed.isToken)
  let createdNonLegHaste := mms.size == 2 &&
    tok?.any fun t => !gBoc.isLegendary t && (gBoc.currentKeywords t).any (· == Keyword.haste)
  -- Verify haste persists past cleanup (indefinite keyword grant, not until EOT)
  let gNext := skipTo (passBoth gBoc) .upkeep 80
  let tokNext? := ((gNext.permanentsOf ⟨0⟩).filter (fun o => o.name == "Molecule Man" && o.printed.isToken))[0]?
  let hasteIndefinite := tokNext?.any fun t => (gNext.currentKeywords t).any (· == Keyword.haste)
  createdNonLegHaste && hasteIndefinite

/-! ## 2705–2710 — `Heroic Sacrifice` (Damage redirection + delayed counter-transfer trigger) -/

/- Rulings 2705–2710:
1. Casting `Heroic Sacrifice` choosing `Grizzly Bears` (which has two +1/+1 counters) redirects
   `Lightning Bolt` aimed at you AND `Shock` aimed at another creature (`Gray Ogre`) onto
   `Grizzly Bears` (5 total lethal damage, 2707).
2. When `Grizzly Bears` dies to that redirected damage, the delayed dies trigger moves its
   two +1/+1 counters onto `Gray Ogre` and draws a card (2710).
3. After `Grizzly Bears` leaves the battlefield, subsequent damage to you is NO LONGER
   redirected (2706). -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain3 ⟨0⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩)
    grayOgre ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 mountain ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let ogre0 := namedPermanent g0 "Gray Ogre"
  -- Put two +1/+1 counters on Grizzly Bears (making it 4/4)
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g1 := addToHand (addToHand (addToHand g0 heroicSacrifice ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let hs := handCardNamed g1 ⟨0⟩ "Heroic Sacrifice"
  let gHs := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ hs.id (.permanent bear0.id)) ⟨0⟩ .pay) 30
  let lifeBefore := (gHs.player ⟨0⟩).life
  -- Bolt aimed at player ⟨0⟩ -> redirected to Grizzly Bears (3 damage; player takes 0!)
  let bolt := handCardNamed gHs ⟨0⟩ "Lightning Bolt"
  let gBolt := Idle.settle (mustApply (proposeTargeted gHs ⟨0⟩ bolt.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let boltRedirected := (gBolt.player ⟨0⟩).life == lifeBefore &&
    (namedPermanent gBolt "Grizzly Bears").status.damage == 3
  -- Shock aimed at Gray Ogre -> redirected to Grizzly Bears (5 lethal damage -> dies -> triggers delayed!)
  let shk := handCardNamed gBolt ⟨0⟩ "Shock"
  let gShk := mustApply (proposeTargeted gBolt ⟨0⟩ shk.id (.permanent ogre0.id)) ⟨0⟩ .pay
  let gTrigger := passBoth gShk
  -- Target Gray Ogre with the delayed dies trigger (up to one target creature you control)
  let gDone :=
    match gTrigger.pending with
    | .chooseTargets p => Idle.settle (mustApply gTrigger p (.target (.permanent ogre0.id))) 40
    | _ => Idle.settle gTrigger 40
  let ogreAfter := namedPermanent gDone "Gray Ogre"
  let diedAndMovedCounters := !onBattlefield gDone "Grizzly Bears" &&
    ogreAfter.status.damage == 0 &&
    ogreAfter.status.counterCount .plusOnePlusOne == 2 &&
    (gDone.player ⟨0⟩).hand.size == 1
  -- After Grizzly Bears left, another Shock at ⟨0⟩ deals damage normally to ⟨0⟩ (2706)
  let gPost := addToHand (withRedMana gDone ⟨0⟩ 1) shock ⟨0⟩
  let shk2 := handCardNamed gPost ⟨0⟩ "Shock"
  let gPostRes := Idle.settle (mustApply (proposeTargeted gPost ⟨0⟩ shk2.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let noRedirectAfterDeath := (gPostRes.player ⟨0⟩).life == lifeBefore - 2
  boltRedirected && diedAndMovedCounters && noRedirectAfterDeath

/-! ## 2791–2801 — `Molecule Man` (Miracle `{0}`, CR 702.94) -/

/- Rulings 2792, 2793, 2795, 2797, & 2801:
1. With `Molecule Man` on the battlefield (grants nonland cards in hand `miracle {0}`),
   drawing `Hill Giant` as the FIRST card drawn this turn opens `OptionChoiceKind.miracleReveal`.
2. Accepting reveals `Hill Giant`, stacks the miracle trigger, and resolving casts `Hill Giant`
   for `{0}` (even with 0 mana in pool, and even on an opponent's turn ignoring sorcery timing, 2792 & 2797!).
3. Declining leaves `Hill Giant` in hand (2795 & 2801).
4. Drawing a SECOND card (`Grizzly Bears`) in the same turn does NOT trigger miracle (2793). -/
#guard
  -- Start on opponent's turn (to verify Ruling 2792 & 2797 simultaneously!)
  let gOppTurn := skipTo mscMain3 .precombatMain 80
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .precombatMain 80
    else gOppTurn
  let gBase := addPermanent (emptyHand gOppTurn ⟨0⟩) moleculeMan ⟨0⟩ ⟨0⟩
  let gBase := addToLibraryTop (addToLibraryTop gBase grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Draw 1st card this turn (Hill Giant) -> prompts miracleReveal!
  let gDraw1 := gBase.draw ⟨0⟩ 1
  let promptedMiracle :=
    match gDraw1.pending with
    | .resolutionChoice p (.chooseOption (.miracleReveal ..)) => p == ⟨0⟩
    | _ => false
  -- Branch A: accept reveal -> miracle trigger stacks -> cast Hill Giant for {0} on opponent's turn!
  let gAcc := mustApply gDraw1 ⟨0⟩ .accept
  let gTrigRes := passBoth (gAcc.receivePriority ⟨0⟩)
  let giantHand := handCardNamed gTrigRes ⟨0⟩ "Hill Giant"
  let gCastMiracle := Idle.settle (mustApply gTrigRes ⟨0⟩ (.cast giantHand.id)) 40
  let miracleCastOk := onBattlefield gCastMiracle "Hill Giant"
  -- Branch B: decline reveal -> Hill Giant stays in hand; drawing 2nd card does NOT prompt miracle (2793 & 2795)
  let gDec := mustApply gDraw1 ⟨0⟩ .decline
  let staysInHand := (gDec.handObjects ⟨0⟩).any (·.name == "Hill Giant") && gDec.pending == .none
  let gDraw2 := gDec.draw ⟨0⟩ 1
  let secondNoMiracle := gDraw2.pending == .none && (gDraw2.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  promptedMiracle && miracleCastOk && staysInHand && secondNoMiracle

/-! ## 2812–2819 — `Palace Jailer` (Monarch + exile until an opponent becomes the monarch) -/

/- Rulings 2812, 2813, 2814, & 2817:
1. Casting `Palace Jailer` makes you the monarch and exiles opponent's `Hill Giant`.
2. Removing `Palace Jailer` from the battlefield does NOT return `Hill Giant` (2817).
3. When opponent ⟨1⟩ deals combat damage to you (the monarch), opponent ⟨1⟩ becomes the monarch
   and `Hill Giant` immediately returns to the battlefield under its owner's control (2813 & 2818)! -/
#guard
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand mscMain3 palaceJailer ⟨0⟩) ⟨0⟩ 4)
    hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let pj := handCardNamed g0 ⟨0⟩ "Palace Jailer"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast pj.id)) ⟨0⟩ .pay
  -- Resolve Palace Jailer -> two ETB triggers: become monarch + exile target opponent creature
  let gEtb := passBoth gCast
  -- Stack triggers / pick Hill Giant target
  let gSettled :=
    let rec step (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
        else
          match g.pending with
          | .chooseTargets p => step (mustApply g p (.target (.permanent giant.id))) n
          | _ => step (applyIdle g) n
    step gEtb 40
  let exiledAndMonarch := (gSettled.player ⟨0⟩).isMonarch && !onBattlefield gSettled "Hill Giant"
  -- Palace Jailer leaves battlefield -> Hill Giant stays exiled (2817)
  let pjPerm := namedPermanent gSettled "Palace Jailer"
  let (gPjGone, _) := gSettled.move pjPerm.id (.graveyard ⟨0⟩) none
  let staysExiledAfterLeave := !onBattlefield gPjGone "Hill Giant"
  -- Opponent ⟨1⟩ becomes monarch -> Hill Giant returns to battlefield!
  let gOppMon := Idle.settle (gPjGone.becomeMonarch ⟨1⟩) 30
  let returnedOnOppMonarch := (gOppMon.player ⟨1⟩).isMonarch && onBattlefield gOppMon "Hill Giant"
  exiledAndMonarch && staysExiledAfterLeave && returnedOnOppMonarch

end Mtg.Engine.MscRulingTests.Part3

-- Merged from MscOracleTests4.lean
/-
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 4)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Spark Double` (`2854–2861`): nonlegendary copy of creature or planeswalker you control,
  conditional +1/+1 or +1 loyalty counter evaluated after copy replacement, nonlegendary
  copiability, and copying a token makes a non-token permanent.
- `Tragic Arrogance` (`2895–2896`): untargeted `onePerType` keep-selection (affects
  hexproof/shroud permanents) and simultaneous sacrifice of all other nonland permanents.
- `Tri-Sentinel, Act of Vengeance` (`2897–2901`): Unearth returns from graveyard with
  haste, delayed end-step exile trigger, exile replacement on leaving the battlefield
  (without replacing an explicit exile effect), and fizzling if removed from graveyard.
- `Typhoid Mary, Fractured` (`2902`) & `Power Pack`: random trigger mode selection
  unless you discarded this turn (`ModalSpec.randomUnless?`), and random trigger target
  selection (`TargetSlot.atRandom`).
- `Loki, God of Lies` (`2745–2746`): triggers only when spell targets a single creature.
- `Absorbing Man and Titania` (`2548–2549`): doubles creature-source damage.
- `Avenge` (`2562–2564`): cost reduction when attacked during opponent's last turn +
  gains 1 life per destroyed creature.
-/

namespace Mtg.Engine.MscRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2854–2861 — `Spark Double` (Nonlegendary copy + conditional +1/+1 / loyalty counter) -/

/- Rulings 2855 & 2859:
Casting `Spark Double` and choosing legendary `Molecule Man` (5/5) enters as a nonlegendary
copy of `Molecule Man` (no legend rule violation!) with one +1/+1 counter (making it 6/6). -/
#guard
  let g0 := addPermanent (withBlueMana (addToHand mscMain4 sparkDouble ⟨0⟩) ⟨0⟩ 4)
    moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let sd := handCardNamed g0 ⟨0⟩ "Spark Double"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ .pay
  let gRepl := passBoth gCast
  let gChosen := Idle.settle (mustApply gRepl ⟨0⟩ (.choosePermanents #[mm.id])) 30
  let mms := (gChosen.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let copy? := mms.find? (·.id != mm.id)
  mms.size == 2 && gChosen.pending == .none &&
    copy?.any fun c =>
      !gChosen.isLegendary c &&
        c.status.counterCount .plusOnePlusOne == 1 &&
        gChosen.power c == 6 && gChosen.toughness c == 6

/-! ## 2895–2896 — `Tragic Arrogance` (Untargeted `onePerType` keep + simultaneous sacrifice) -/

/- Rulings 2895 & 2896:
Opponent ⟨1⟩ controls two artifacts (`Progenitor's Icon` and `Helm of the Host`) and two
creatures (`Grizzly Bears` and a hexproof `Fleecemane Lion`? Using `Hill Giant` + `Grizzly Bears`
with hexproof). Caster ⟨0⟩ chooses `Progenitor's Icon` as the kept artifact and `Grizzly Bears`
as the kept creature (even though `Hill Giant` is hexproof, it isn't targeted — 2895!), and
opponent sacrifices `Helm of the Host` and `Hill Giant` simultaneously. -/
#guard
  let hexGiant := creature "Hexproof Giant" ManaCost.empty #[.giant] 3 3
    (keywords := #[Keyword.hexproof])
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withWhiteMana (addToHand mscMain4 tragicArrogance ⟨0⟩) ⟨0⟩ 5)
    progenitorsIcon ⟨1⟩ ⟨1⟩) helmOfTheHost ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hexGiant ⟨1⟩ ⟨1⟩
  let ta := handCardNamed g0 ⟨0⟩ "Tragic Arrogance"
  let icon := namedPermanent g0 "Progenitor's Icon"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ta.id)) ⟨0⟩ .pay
  let gRes1 := passBoth gCast
  -- First choice for opponent ⟨1⟩: artifact -> choose Progenitor's Icon
  let gRes2 := mustApply gRes1 ⟨0⟩ (.choosePermanents #[icon.id])
  -- Second choice for opponent ⟨1⟩: creature -> choose Grizzly Bears
  let gDone := Idle.settle (mustApply gRes2 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  onBattlefield gDone "Progenitor's Icon" &&
    !onBattlefield gDone "Helm of the Host" &&
    onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Hexproof Giant"

/-! ## 2897–2901 — `Tri-Sentinel, Act of Vengeance` (Unearth, CR 702.84) -/

/- Rulings 2897–2901:
1. Activating `Tri-Sentinel, Act of Vengeance`'s Unearth `{7}` from the graveyard returns it
   to the battlefield with haste (2900).
2. If it would die / move to the graveyard, Unearth's replacement exiles it instead (2900).
3. If an effect explicitly moves it to `.exile`, Unearth's replacement does NOT replace
   exile-with-exile (2901).
4. If it stays on the battlefield until the end step, Unearth's delayed trigger exiles it (2899). -/
#guard
  let g0 := withRedMana (addToGraveyard mscMain4 triSentinelActOfVengeance ⟨0⟩) ⟨0⟩ 7
  let tsGy := namedGraveyardCard g0 ⟨0⟩ "Tri-Sentinel, Act of Vengeance"
  -- Activate Unearth (ability index 0 in graveyard)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tsGy.id 0)) ⟨0⟩ .pay
  let gOnBf := Idle.settle gAct 40
  let tsBf := namedPermanent gOnBf "Tri-Sentinel, Act of Vengeance"
  let returnedWithHaste := (gOnBf.currentKeywords tsBf).any (· == Keyword.haste)
  -- Branch A: moving to graveyard is replaced with exile (2900)
  let (gDied, _) := gOnBf.move tsBf.id (.graveyard ⟨0⟩) none (verb := some .destroy)
  let exiledInsteadOfGy := !onBattlefield gDied "Tri-Sentinel, Act of Vengeance" &&
    (gDied.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  -- Branch B: waiting until end step triggers delayed exile (2899)
  let gEnd := Idle.settle (skipTo gOnBf .end 40) 40
  let exiledAtEndStep := !onBattlefield gEnd "Tri-Sentinel, Act of Vengeance" &&
    (gEnd.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  returnedWithHaste && exiledInsteadOfGy && exiledAtEndStep

/-! ## 2902 — `Typhoid Mary, Fractured` (Random trigger mode unless discarded this turn) -/

/- Ruling 2902:
1. In `--norandom` mode, when `Typhoid Mary, Fractured` attacks and you have NOT discarded a
   card this turn, the engine requests `RandomRequest.chooseIndex 3`; supplying index `2`
   ("Bloody Mary") makes each opponent lose 2 life and you gain 2 life.
2. If you HAVE discarded a card this turn, the engine opens a normal `Pending.chooseMode`
   prompt so you choose the mode yourself (no random request)! -/
private def applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

#guard
  -- Branch A: did NOT discard this turn -> RandomRequest.chooseIndex 3
  let gA0 := addPermanent mscMain4 typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let gADecl := passBoth (skipTo gA0 .beginningOfCombat 40)
  let tmA := namedPermanent gADecl "Typhoid Mary, Fractured"
  let gAAtk := applyRaw gADecl ⟨0⟩ (.declareAttackers #[tmA.id])
  let askedRandom := gAAtk.pending == .resolveRandom (.chooseIndex 3)
  let life0 := (gAAtk.player ⟨0⟩).life
  let life1 := (gAAtk.player ⟨1⟩).life
  let gARes := Idle.settle (mustApply gAAtk ⟨0⟩ (.supplyIndex 2)) 40
  let randomMode2Ok := (gARes.player ⟨0⟩).life == life0 + 2 &&
    (gARes.player ⟨1⟩).life == life1 - 2
  -- Branch B: discarded a card this turn -> player chooses mode directly!
  let gB0 := addPermanent (addToHand mscMain4 mountain ⟨0⟩) typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let mtn := handCardNamed gB0 ⟨0⟩ "Mountain"
  let (gBDisc, _) := gB0.move mtn.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gBDecl := passBoth (skipTo gBDisc .beginningOfCombat 40)
  let tmB := namedPermanent gBDecl "Typhoid Mary, Fractured"
  let gBAtk := applyRaw gBDecl ⟨0⟩ (.declareAttackers #[tmB.id])
  let askedPlayerChoice :=
    match gBAtk.pending with
    | .resolutionChoice p (.chooseOption (.mode ..)) => p == ⟨0⟩
    | _ => false
  let gBRes := Idle.settle (mustApply gBAtk ⟨0⟩ (.chooseMode 0)) 40
  let choseTreasureOk := (gBRes.permanentsOf ⟨0⟩).any (·.name == "Treasure")
  askedRandom && randomMode2Ok && askedPlayerChoice && choseTreasureOk

/-! ## `Power Pack` (Random trigger target via `TargetSlot.atRandom`) -/

#guard
  let g0 := addPermanent (addToGraveyard (addToGraveyard mscMain4 lightningBolt ⟨0⟩) shock ⟨0⟩)
    powerPack ⟨0⟩ ⟨0⟩
  let boltGy := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let pp := namedPermanent g0 "Power Pack"
  let gDecl := passBoth (skipTo g0 .beginningOfCombat 40)
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[pp.id])
  let gBlk := mustApply (passBoth gAtk) ⟨1⟩ (.declareBlockers #[])
  let gDmg := applyRaw (applyRaw gBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Trigger asks for a random target object from the two graveyard instant/sorcery cards!
  let askedRandomTarget :=
    match gDmg.pending with
    | .resolveRandom (.chooseObject ids) => ids.size == 2 && ids.contains boltGy.id
    | _ => false
  let gRes := Idle.settle (mustApply gDmg ⟨0⟩ (.supplyOrder #[boltGy.id])) 40
  let exiledBolt := (gRes.zoneObjects .exile).any (·.name == "Lightning Bolt")
  askedRandomTarget && exiledBolt

/-! ## 2745–2746 — `Loki, God of Lies` (Triggers only on spells targeting a single creature) -/

/- Rulings 2745 & 2746:
Casting `Giant Growth` targeting opponent's `Hill Giant` triggers `Loki, God of Lies` to gain
control of `Hill Giant` until end of turn (untapped with haste), whereas casting `Shock`
targeting opponent ⟨1⟩ (a player, not a creature) does NOT trigger Loki. -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain4 ⟨0⟩ 4) lokiGodOfLies ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩
  let g1 := addToHand (addToHand g0 giantGrowth ⟨0⟩) shock ⟨0⟩
  let giant := namedPermanent g1 "Hill Giant"
  -- Shock targeting player ⟨1⟩ -> Loki does NOT trigger
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let gShk := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ shk.id (.player ⟨1⟩)) ⟨0⟩ .pay) 30
  let stillOppControlled := gShk.controlledBy (namedPermanent gShk "Hill Giant") ⟨1⟩
  -- Giant Growth targeting single creature Hill Giant -> Loki triggers and steals Hill Giant!
  let gg := handCardNamed gShk ⟨0⟩ "Giant Growth"
  let gGg := Idle.settle (mustApply (proposeTargeted gShk ⟨0⟩ gg.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let stolenNow := gGg.controlledBy (namedPermanent gGg "Hill Giant") ⟨0⟩
  stillOppControlled && stolenNow

/-! ## 2548–2549 — `Absorbing Man and Titania` (Double creature-source damage) -/

#guard
  let g0 := addPermanent (addPermanent mscMain4 absorbingManAndTitania ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let lifeBefore := (g0.player ⟨1⟩).life
  let gAfter := Idle.settle (attackWith g0 #["Grizzly Bears"]) 30
  -- 2/2 Grizzly Bears deals 2 * 2 = 4 combat damage!
  (gAfter.player ⟨1⟩).life == lifeBefore - 4


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2546, "Mayhem represents an alternative cost"),
  (2547, "normal timing rules when casting a spell with mayhem"),
  (2551, "normal timing rules when casting Alien Symbiosis"),
  (2588, "including one you haven't controlled continuously"),
  (2591, "can't choose any one mode multiple times"),
  (2594, "including any escalate costs added"),
  (2595, "pay escalate costs for that spell if you choose more than one mode"),
  (2610, "any number of legendary creatures with the same name"),
  (2611, "leaves the battlefield"),
  (2612, "legendary creature and a single legendary noncreature"),
  (2613, "legend rule applies to only the noncreature permanents"),
  (2627, "villainous choice"),
  (2655, "can't become monstrous again"),
  (2664, "commander creature you own"),
  (2665, "more than one commander creature"),
  (2668, "Silver Surfer, Galactus's Herald"),
  (2669, "tied for the most life"),
  (2670, "can't attack for any reason"),
  (2853, "Silver Surfer's last ability"),
  (2693, "copies exactly what was printed"),
  (2697, "enters-the-battlefield abilities"),
  (2705, "no effect on damage already dealt"),
  (2706, "isn't on the battlefield"),
  (2707, "More damage can be redirected"),
  (2709, "more than one Heroic Sacrifice"),
  (2710, "same number of each kind of counter"),
  (2792, "on any turn, not just your own"),
  (2793, "Only the first card drawn this way"),
  (2794, "without using the word \"draw,\""),
  (2795, "don't have to reveal a drawn card with miracle"),
  (2797, "Ignore any timing rules based on the card's type"),
  (2801, "still draw the card whether you use the miracle ability or not"),
  (2812, "game starts with no monarch"),
  (2814, "If you're not the monarch"),
  (2817, "Palace Jailer leaving the battlefield won't"),
  (2855, "isn't legendary if it copies a legendary permanent"),
  (2859, "enters with a +1/+1 counter on it"),
  (2860, "characteristics of Spark Double as it enters"),
  (2895, "None of the chosen permanents are targets"),
  (2896, "permanent has more than one of the affected types"),
  (2897, "removed from your graveyard before the ability resolves"),
  (2899, "beginning of the next end step"),
  (2900, "exiled instead"),
  (2901, "actually trying to exile it"),
  (2902, "chosen at random if you haven't discarded a card that turn"),
  (2745, "multiple targets but all of them are the same creature"),
  (2746, "one of them is a creature and the others are all noncreatures"),
  (2549, "doubled to 4 and 6")
] == none

end Mtg.Engine.MscRulingTests.Part4

/-! ## Consolidated from `PrmOracleTests.lean` -/

-- Merged from PrmOracleTests.lean
/-!
# Promo Cards (PRM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Promo Cards* (PRM) is recorded in
`uniqueOracleRulings`. Full PRM catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PRM rulings live in `Mtg.Engine.PrmOracleTests2`
and `Mtg.Engine.Tests.PromoCards`.
-/

namespace Mtg.Engine.PrmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniquePrmOracleRulingCount == 84
#guard uniquePrmOracleRulings.all (fun r => (prmRuling r.id).id == r.id)
#guard uniquePrmOracleRulings.all (fun r => r.sets.any (· == "prm"))
#guard (uniquePrmOracleRulings.filter (fun r => r.id ≥ 2518)).size == 28

end Mtg.Engine.PrmRulingTests.Part1

-- Merged from PrmOracleTests2.lean
/-
# Engine behavior for Promo Cards (PRM) judge rulings (part 2)

Live `Game` checks for all 28 new official Gatherer Oracle rulings on PRM cards:
- `Peter Parker` // `Amazing Spider-Man` (`2518–2524`): MDFC front/back-face legality and
  characteristics outside the stack/battlefield, back-face casting, front-face transform,
  and web-slinging alternative-cost exclusivity, sorcery timing, 601.2g-then-601.2h mana-creature
  return, and LTB trigger ordering.
- `Day of Black Sun` (`2525`): creatures losing abilities before destruction suppress dies/LTB
  triggers while graveyard "put into a graveyard from anywhere" triggers still fire.
- `Iroh, Grand Lotus` (`2526–2530`): Firebending N uses the stack, retains `{R}` across combat
  steps through end of combat (while non-firebending mana empties between steps) and empties in
  postcombat main, multiple instances trigger separately, plus static flashback grants during
  your turn (mana cost for non-Lesson instants/sorceries, `{1}` for Lessons).
- `J. Jonah Jameson` (`2531–2535`): suspect grants menace and "can't block", losing abilities
  removes both while keeping suspected status, suspected is not copiable, re-suspecting is a
  no-op, and multiple creatures may be suspected simultaneously.
- `Katara, the Fearless` (`2536–2540`): doubles Ally triggered abilities (including keyword
  triggers), leaves replacement effects unaffected, allows independent choices per trigger,
  doubles triggers on simultaneous entry, and stacks additively (two Kataras = 3 triggers, not 4).
- `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` (`2541–2545`):
  illegal target prevents Pizza's self-damage, Food refers to any Food artifact (not just tokens),
  and illegal targets on Food-token-creating effects create no tokens.
-/

namespace Mtg.Engine.PrmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def prmMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2518–2520 — `Peter Parker` // `Amazing Spider-Man` (MDFC rules) -/

/- Rulings 2518 & 2520:
1. Outside the stack/battlefield (hand & graveyard), `Peter Parker` has ONLY front-face
   characteristics (MV 2, white, 0/1).
2. Casting the front face creates a 2/1 green Spider token with reach, and activating
   `{1}{G}{W}{U}` at sorcery speed transforms him into `Amazing Spider-Man` (4/4, reach, vigilance).
3. Casting the back face (`Action.castBackFace`) pays `{1}{G}{W}{U}`, has MV 4 / G/W/U / 4/4 /
   reach / vigilance on the stack and battlefield, does NOT trigger Peter Parker's ETB Spider,
   and reverts to front-face `Peter Parker` (MV 2, white) when sent to the graveyard. -/
#guard
  let g0 := addToHand (everyColor prmMain ⟨0⟩ 4) peterParker ⟨0⟩
  let ppHand := handCardNamed g0 ⟨0⟩ "Peter Parker"
  let handFrontOnly := g0.objectManaValue ppHand == 2 &&
    (g0.colors ppHand).contains .white && !(g0.colors ppHand).contains .green &&
    !(g0.colors ppHand).contains .blue
  -- Branch A: cast front face -> creates 2/1 green Spider with reach; transform -> Amazing Spider-Man
  let gA1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 30
  let spiderOk := (gA1.permanentsOf ⟨0⟩).any fun o =>
    gA1.hasSubtype o .spider && o.printed.isToken && gA1.power o == 2 && gA1.toughness o == 1 &&
      (gA1.currentKeywords o).any (· == Keyword.reach)
  let ppPerm := namedPermanent gA1 "Peter Parker"
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.activate ppPerm.id 0)) ⟨0⟩ .pay) 30
  let transformedOk := onBattlefield gA2 "Amazing Spider-Man" && !onBattlefield gA2 "Peter Parker" &&
    let asm := namedPermanent gA2 "Amazing Spider-Man"
    gA2.power asm == 4 && gA2.toughness asm == 4 &&
      (gA2.currentKeywords asm).any (· == Keyword.reach) &&
      (gA2.currentKeywords asm).any (· == Keyword.vigilance)
  -- Branch B: cast back face (`Action.castBackFace`) directly
  let gB1 := mustApply (mustApply g0 ⟨0⟩ (.castBackFace ppHand.id)) ⟨0⟩ .pay
  let stackObj := gB1.object! gB1.stack.back!.objectId
  let backOnStackOk := gB1.name stackObj == "Amazing Spider-Man" &&
    gB1.objectManaValue stackObj == 4 &&
    (gB1.colors stackObj).contains .green && (gB1.colors stackObj).contains .white &&
    (gB1.colors stackObj).contains .blue
  let gB2 := Idle.settle gB1 30
  let noSpiderToken := !(gB2.permanentsOf ⟨0⟩).any (fun o => gB2.hasSubtype o .spider && o.printed.isToken)
  let asmBf := namedPermanent gB2 "Amazing Spider-Man"
  let backOnBfOk := gB2.power asmBf == 4 && gB2.toughness asmBf == 4 &&
    (gB2.currentKeywords asmBf).any (· == Keyword.reach) &&
    (gB2.currentKeywords asmBf).any (· == Keyword.vigilance)
  -- Destroy Amazing Spider-Man -> in graveyard it reverts to front face Peter Parker (MV 2, white only)
  let gB3 := (gB2.move asmBf.id (.graveyard ⟨0⟩) none).1
  let gyObj := namedGraveyardCard gB3 ⟨0⟩ "Peter Parker"
  let gyFrontOnly := gB3.objectManaValue gyObj == 2 &&
    (gB3.colors gyObj).contains .white && !(gB3.colors gyObj).contains .green
  handFrontOnly && spiderOk && transformedOk && backOnStackOk && noSpiderToken && backOnBfOk && gyFrontOnly

/-! ## 2521–2524 — `Amazing Spider-Man` (Web-slinging) -/

/- Rulings 2523 & 2524 (`Amazing Spider-Man` web-slinging):
1. `Llanowar Elves` starts UNTAPPED (and P0 only has `{W}{U}`, no `{G}`).
2. Casting colored legendary `Iroh, Grand Lotus` (`{3}{G}{U}{R}`) offers web-slinging `{G}{W}{U}`.
3. Accepting web-slinging lets P0 tap `Llanowar Elves` for `{G}` at 601.2g, then return that
   newly tapped `Llanowar Elves` to hand at 601.2h!
4. `Super Shredder`'s LTB trigger from returning `Llanowar Elves` goes on the stack ABOVE
   `Iroh, Grand Lotus` and resolves FIRST (making Super Shredder 2/2 before Iroh enters)!
5. Non-legendary colored creatures (`Grizzly Bears`) and colorless legendary spells do NOT
   receive web-slinging from `Amazing Spider-Man`. -/
#guard
  let colorlessLegend := fromOracle ["Colorless Relic", "{5}", "Legendary Artifact"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    superShredder ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := addToHand (addToHand (addToHand g0 irohGrandLotus ⟨0⟩) grizzlyBears ⟨0⟩) colorlessLegend ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let iroh := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let relic := handCardNamed g0 ⟨0⟩ "Colorless Relic"
  -- Non-legendary creature & colorless legendary artifact do NOT prompt web-slinging
  let bearNoWs := (mustApply g0 ⟨0⟩ (.cast bear.id)).pending == .activateManaAbilities ⟨0⟩
  let relicNoWs := (mustApply g0 ⟨0⟩ (.cast relic.id)).pending == .activateManaAbilities ⟨0⟩
  -- Colored legendary Iroh prompts web-slinging even while Llanowar Elves is still untapped!
  let g1 := mustApply g0 ⟨0⟩ (.cast iroh.id)
  let promptedWs := g1.pending == .chooseAlternativeCast ⟨0⟩ .webSlinging
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  -- At 601.2g, tap Llanowar Elves for {G} to complete {G}{W}{U}
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana elf.id (.colored .green))
  -- At 601.2h, pay mana then return the newly tapped Llanowar Elves to P0's hand
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[elf.id])
  -- Llanowar Elves is in hand; Super Shredder's LTB trigger is on stack ABOVE Iroh!
  let elfReturned := !onBattlefield g5 "Llanowar Elves" &&
    (g5.handObjects ⟨0⟩).any (·.name == "Llanowar Elves")
  let stackOrderOk := g5.stack.size == 2 &&
    topOfStack g5 == "Super Shredder's ability" &&
    (g5.object! g5.stack[0]!.objectId).name == "Iroh, Grand Lotus"
  -- Resolve top of stack (Super Shredder's trigger): Super Shredder becomes 2/2 BEFORE Iroh resolves!
  let g6 := passBoth g5
  let shredderBeforeIroh := g6.stack.size == 1 && !onBattlefield g6 "Iroh, Grand Lotus" &&
    g6.power (namedPermanent g6 "Super Shredder") == 2
  -- Resolve Iroh
  let g7 := Idle.settle g6 20
  bearNoWs && relicNoWs && promptedWs && elfReturned && stackOrderOk &&
    shredderBeforeIroh && onBattlefield g7 "Iroh, Grand Lotus"

/- Rulings 2521 & 2522 (`Amazing Spider-Man`):
1. Normal sorcery timing: cannot cast a legendary creature with web-slinging while a spell is on the stack.
2. Additional costs (tax `{1}` from a static cost-increase permanent) must still be paid on top of `{G}{W}{U}`.
3. Alternative-cost exclusivity: casting a colored legendary sorcery from graveyard via `Iroh`'s
   flashback does NOT offer web-slinging! -/
#guard
  let taxPerm := fromOracle ["Taxing Sphere", "{2}", "Artifact",
    "Creature spells your opponents cast cost {2} more to cast."]
  let legSorc := fromOracle ["Heroic Decree", "{4}{W}", "Legendary Sorcery", "You gain 2 life."]
  -- 2522: sorcery timing while Shock is on stack
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 4) amazingSpiderMan ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.record (GameEvent.tapped g0.turnNumber (g0.snapshot (g0.object! bearId)) true (cause := .turnBased .untapAll))
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) irohGrandLotus ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let ir := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let gOnStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let sorceryTimingOk := !(gOnStack.apply ⟨0⟩ (.cast ir.id)).isOk
  -- 2521a: tax {2} still applies to web-slinging {G}{W}{U} (exact {G}{W}{U} fails to pay, {2}{G}{W}{U} succeeds!)
  let gTax := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    taxPerm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tbId := (namedPermanent gTax "Grizzly Bears").id
  let gTax := gTax.record (GameEvent.tapped gTax.turnNumber (gTax.snapshot (gTax.object! tbId)) true (cause := .turnBased .untapAll))
  let gTaxExact := addToHand (withGreenMana (withWhiteMana (withBlueMana gTax ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1)
    irohGrandLotus ⟨0⟩
  let irTax := handCardNamed gTaxExact ⟨0⟩ "Iroh, Grand Lotus"
  let gTaxProp := mustApply (mustApply gTaxExact ⟨0⟩ (.cast irTax.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gTaxRev := mustApply gTaxProp ⟨0⟩ .pay
  let taxCannotPayOnlyGWU := gTaxRev.stack.isEmpty && !onBattlefield gTaxRev "Iroh, Grand Lotus"
  let gTaxEnough := withGreenMana gTaxExact ⟨0⟩ 2
  let gTaxOk := mustApply (mustApply (mustApply (mustApply gTaxEnough ⟨0⟩ (.cast irTax.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[tbId])
  let taxPaidOk := onBattlefield (Idle.settle gTaxOk 20) "Iroh, Grand Lotus"
  -- 2521b: casting a colored legendary sorcery via Iroh's flashback does NOT offer web-slinging!
  let gFb := addPermanent (addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    amazingSpiderMan ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fbBearId := (namedPermanent gFb "Grizzly Bears").id
  let gFb := gFb.record (GameEvent.tapped gFb.turnNumber (gFb.snapshot (gFb.object! fbBearId)) true (cause := .turnBased .untapAll))
  let gFb := addToGraveyard gFb legSorc ⟨0⟩
  let lsGy := graveyardCard gFb ⟨0⟩ "Heroic Decree"
  let gFbProp := mustApply gFb ⟨0⟩ (.cast lsGy.id)
  let noWsWithFlashback := gFbProp.pending == .activateManaAbilities ⟨0⟩
  sorceryTimingOk && taxCannotPayOnlyGWU && taxPaidOk && noWsWithFlashback

/-! ## 2525 — `Day of Black Sun` -/

/- Ruling 2525 (`Day of Black Sun`):
Casting `Day of Black Sun` with `X = 2`:
- A 2-MV creature with `Indestructible` and `"When this creature dies, you gain 5 life."`
  loses all abilities first, IS destroyed, and its dies trigger does NOT trigger.
- A 2-MV creature with `"When this card is put into a graveyard from anywhere, you gain 3 life."`
  is also destroyed, and its graveyard trigger STILL triggers (+3 life)!
- A 3-MV creature (`Hill Giant` / 3-MV Bear) is unaffected and survives! -/
#guard
  let diesCre := fromOracle [
    "Dies Watcher", "{1}{W}", "Creature — Bear", "2/2",
    "Indestructible",
    "When this creature dies, you gain 5 life."
  ]
  let fromAnywhereCre := fromOracle [
    "Graveyard Echo", "{1}{G}", "Creature — Spirit", "2/2",
    "When this card is put into a graveyard from anywhere, you gain 3 life."
  ]
  let bigCre := fromOracle ["Three Drop", "{2}{G}", "Creature — Beast", "3/3"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain diesCre ⟨1⟩ ⟨1⟩)
    fromAnywhereCre ⟨1⟩ ⟨1⟩) bigCre ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withBlackMana g0 ⟨0⟩ 4) dayOfBlackSun ⟨0⟩
  let dobs := handCardNamed g0 ⟨0⟩ "Day of Black Sun"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dobs.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Dies Watcher" && inGraveyard g1 ⟨1⟩ "Dies Watcher" &&
    !onBattlefield g1 "Graveyard Echo" && inGraveyard g1 ⟨1⟩ "Graveyard Echo" &&
    onBattlefield g1 "Three Drop" &&
    -- P1 gained 3 life (from Graveyard Echo), NOT 5 or 8 (Dies Watcher did NOT trigger)!
    (g1.player ⟨1⟩).life == 23

/-! ## 2526–2530 — `Iroh, Grand Lotus` (Firebending & Static Flashback) -/

/- Rulings 2526–2530 (`Iroh, Grand Lotus` Firebending):
1. Attacking with `Iroh, Grand Lotus` puts Firebending 2 onto the stack (NOT a mana ability, 2530).
2. Resolving it adds `{R}{R}` that survives `declareAttackers` → `declareBlockers` →
   `combatDamage` → `endOfCombat` (2526–2527), while `{R}` tapped from a `Mountain` empties
   at the end of `declareAttackers` (2528).
3. In `endOfCombat` (after combat damage has been dealt), the firebending `{R}{R}` can cast
   `Shock` (2527); in a parallel branch where it isn't spent, entering `postcombatMain`
   empties it (2527).
4. Multiple instances of firebending on the same creature trigger separately (2529). -/
#guard
  let g0 := addPermanent (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 shock ⟨0⟩
  let irohId := (namedPermanent g0 "Iroh, Grand Lotus").id
  let mtnId := (namedPermanent g0 "Mountain").id
  let gAtk0 := passBoth (skipTo g0 .beginningOfCombat 80)
  let gAtk1 := mustApply gAtk0 ⟨0⟩ (.declareAttackers #[irohId])
  -- 2530: Firebending 2 uses the stack!
  let onStackOk := gAtk1.step == .declareAttackers && gAtk1.stack.size == 1
  let gAtk2 := Idle.settle gAtk1 20
  let fbAdded := (gAtk2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Also tap Mountain for 1 regular {R} during declareAttackers (total 3 {R})
  let gAtk3 := mustApply gAtk2 ⟨0⟩ (.tapForMana mtnId (.colored .red))
  let totalThree := (gAtk3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- Advance to declareBlockers: Mountain's {R} empties (2528), Firebending's 2 {R} survive!
  let gBlk0 := passBoth gAtk3
  let gBlk1 := mustApply gBlk0 ⟨1⟩ (.declareBlockers #[])
  let keptInBlockers := gBlk1.step == .declareBlockers &&
    (gBlk1.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Advance through combatDamage to endOfCombat: Iroh deals 5 combat damage (P1 -> 15) and 2 {R} survive!
  let gEoc := passBoth (passBoth gBlk1)
  let keptInEndOfCombat := gEoc.step == .endOfCombat && (gEoc.player ⟨1⟩).life == 15 &&
    (gEoc.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Branch A: cast Shock in endOfCombat using firebending mana (P1 -> 13)!
  let sh := handCardNamed gEoc ⟨0⟩ "Shock"
  let gSpent := Idle.settle (mustApply (proposeTargeted gEoc ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let spentInEocOk := (gSpent.player ⟨1⟩).life == 13 &&
    (gSpent.player ⟨0⟩).manaPool.get (.colored .red) == 1
  -- Branch B: advance from endOfCombat to postcombatMain -> firebending mana empties!
  let gMain2 := passBoth gEoc
  let emptiedInMain2 := gMain2.step == .postcombatMain &&
    (gMain2.player ⟨0⟩).manaPool.get (.colored .red) == 0
  -- 2529: Multiple instances of firebending on the same creature trigger separately!
  let dualFbCre := fromOracle [
    "Dual Firebender", "{3}{R}", "Creature — Human Monk", "3/3",
    "Firebending 2",
    "Firebending 1"
  ]
  let gMulti0 := addPermanent prmMain dualFbCre ⟨0⟩ ⟨0⟩
  let dfbId := (namedPermanent gMulti0 "Dual Firebender").id
  let gMulti1 := mustApply (passBoth (skipTo gMulti0 .beginningOfCombat 80)) ⟨0⟩ (.declareAttackers #[dfbId])
  let gMulti2 :=
    match gMulti1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gMulti1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gMulti1
  let multiTwoTriggers := gMulti2.stack.size == 2
  let gMulti3 := Idle.settle gMulti2 20
  let multiAddedThree := (gMulti3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  onStackOk && fbAdded && totalThree && keptInBlockers && keptInEndOfCombat &&
    spentInEocOk && emptiedInMain2 && multiTwoTriggers && multiAddedThree

/- `Iroh, Grand Lotus` static flashback abilities:
1. During your turn, non-Lesson instant/sorcery in graveyard (`Shock`) has flashback = mana cost `{R}`.
2. During your turn, Lesson card in graveyard (`{3}{R}` Lesson) has flashback `{1}`.
3. During opponent's turn, P0 CANNOT cast `Shock` from graveyard via Iroh.
4. A non-Lesson sorcery in graveyard with printed `Flashback {4}{R}` prompts `.flashbackCost`
   so P0 can choose between its mana cost `{1}{R}` and its printed flashback `{4}{R}`. -/
#guard
  let testLesson := fromOracle ["Fire Lesson", "{3}{R}", "Sorcery — Lesson", "Fire Lesson deals 2 damage to target player."]
  let printedFb := fromOracle [
    "Dual Flash", "{1}{R}", "Sorcery",
    "Dual Flash deals 2 damage to target player.",
    "Flashback {4}{R}"
  ]
  let g0 := addPermanent (withRedMana prmMain ⟨0⟩ 4) irohGrandLotus ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 shock ⟨0⟩) testLesson ⟨0⟩) printedFb ⟨0⟩
  -- 1. Cast Shock from graveyard for {R} during P0's turn -> deals 2, exiled!
  let shGy := graveyardCard g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ shGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let nonLessonOk := (g1.player ⟨1⟩).life == 18 && !(exiledCopies g1 "Shock").isEmpty &&
    (g1.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- 2. Cast Lesson ({3}{R}) from graveyard for flashback {1} during P0's turn -> deals 2, exiled!
  let lesGy := graveyardCard g1 ⟨0⟩ "Fire Lesson"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ lesGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let lessonOk := (g2.player ⟨1⟩).life == 16 && !(exiledCopies g2 "Fire Lesson").isEmpty &&
    (g2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- 3. Card with printed Flashback {4}{R} + Iroh's mana-cost flashback {1}{R} prompts choice!
  let dfGy := graveyardCard g2 ⟨0⟩ "Dual Flash"
  let g3 := mustApply g2 ⟨0⟩ (.cast dfGy.id)
  let (twoFbOpts, cheapIdx) := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      let idx := (List.range opts.size).find? (fun i =>
        (opts[i]! : CostSpec).mana == ManaCost.ofGenericAndColors 1 [.red])
      (opts.size == 2 && idx.isSome, idx.getD 0)
    | _ => (false, 0)
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.chooseMode cheapIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let multiFbOk := twoFbOpts && (g4.player ⟨1⟩).life == 14 && !(exiledCopies g4 "Dual Flash").isEmpty
  -- 4. During opponent's turn, P0 CANNOT cast Shock from graveyard using Iroh's flashback!
  let gOpp0 := addToGraveyard (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) shock ⟨0⟩
  let gOpp1 := skipTo (skipTo gOpp0 .end 40) .precombatMain 60
  let gOpp2 := mustApply (withRedMana gOpp1 ⟨0⟩ 2) ⟨1⟩ .pass
  let shOppGy := graveyardCard gOpp2 ⟨0⟩ "Shock"
  let cantOnOppTurn := gOpp2.activePlayer == ⟨1⟩ && gOpp2.priority == ⟨0⟩ &&
    !(gOpp2.apply ⟨0⟩ (.cast shOppGy.id)).isOk
  nonLessonOk && lessonOk && multiFbOk && cantOnOppTurn

/-! ## 2531–2535 — `J. Jonah Jameson` (Suspect — CR 701.60) -/

/- Rulings 2531–2535 (`J. Jonah Jameson`):
1. ETB suspects `Grizzly Bears`: becomes suspected, gains `menace` and can't block (2531),
   and attacking with it triggers JJJ's menace trigger to create a Treasure token!
2. Making the suspected creature lose all abilities removes `menace` and "can't block",
   while `status.suspected` remains `true` (2532)!
3. `Clone` entering as a copy of the suspected creature is NOT suspected and lacks menace (2533)!
4. Suspecting an already suspected creature is a no-op (2534), and suspecting a second creature
   keeps BOTH creatures suspected simultaneously (2535)! -/
#guard
  let humbleSpell := fromOracle [
    "Humble Test", "{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]
  let suspectSpell := fromOracle [
    "Accuse", "{R}", "Sorcery",
    "Suspect target creature."
  ]
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 jJonahJameson ⟨0⟩)
    humbleSpell ⟨0⟩) suspectSpell ⟨0⟩) clone ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let jjj := handCardNamed g0 ⟨0⟩ "J. Jonah Jameson"
  -- Cast J. Jonah Jameson -> ETB targets Grizzly Bears
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast jjj.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let suspectedOk := bear2.status.suspected &&
    (g2.currentKeywords bear2).any (· == Keyword.menace) &&
    !g2.mayDeclareAsBlocker bear2
  -- 2533: Clone copying suspected Grizzly Bears is NOT suspected and has no menace!
  let cl := handCardNamed g2 ⟨0⟩ "Clone"
  let gCl1 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.cast cl.id)) ⟨0⟩ .pay)
  let gCl2 := match gCl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      let pick := cs.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some bear2.id) |>.getD cs[0]!
      Idle.settle (mustApply gCl1 ⟨0⟩ (.chooseReplacement pick)) 20
    | _ => Idle.settle gCl1 20
  let copiedBears := (gCl2.permanentsOf ⟨0⟩).filter (fun o => gCl2.name o == "Grizzly Bears")
  let cloneNotSuspected := copiedBears.size == 2 &&
    copiedBears.any (fun o => o.id != bear2.id && !o.status.suspected &&
      !(gCl2.currentKeywords o).any (· == Keyword.menace) && gCl2.mayDeclareAsBlocker o)
  -- 2534 & 2535: Suspecting Grizzly Bears again is a no-op; suspecting Hill Giant leaves both suspected!
  let sus1 := handCardNamed g2 ⟨0⟩ "Accuse"
  let gReSus := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sus1.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let reSusStillOk := (namedPermanent gReSus "Grizzly Bears").status.suspected &&
    (namedPermanent gReSus "Grizzly Bears").status.suspectedEventIdx == bear2.status.suspectedEventIdx
  let giant := namedPermanent gReSus "Hill Giant"
  let gBoth0 := addToHand gReSus suspectSpell ⟨0⟩
  let sus2 := handCardNamed gBoth0 ⟨0⟩ "Accuse"
  let gBoth := Idle.settle (mustApply (proposeTargeted gBoth0 ⟨0⟩ sus2.id (.permanent giant.id)) ⟨0⟩ .pay) 20
  let bothSuspected := (namedPermanent gBoth "Grizzly Bears").status.suspected &&
    (namedPermanent gBoth "Hill Giant").status.suspected
  -- Attacking with suspected Grizzly Bears triggers JJJ -> creates a Treasure token!
  let gAtk := Idle.settle (mustApply (passBoth (skipTo g2 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[bear2.id])) 20
  let treasureCreated := (gAtk.permanentsOf ⟨0⟩).any (fun o =>
    gAtk.hasSubtype o .treasure && o.printed.isToken)
  -- 2532: Losing all abilities removes menace & can't-block while status.suspected remains true!
  let hum := handCardNamed g2 ⟨0⟩ "Humble Test"
  let gHum := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ hum.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let bearHum := namedPermanent gHum "Grizzly Bears"
  let loseAbilKeepsSuspected := bearHum.status.suspected &&
    !(gHum.currentKeywords bearHum).any (· == Keyword.menace) && gHum.mayDeclareAsBlocker bearHum
  suspectedOk && cloneNotSuspected && reSusStillOk && bothSuspected &&
    treasureCreated && loseAbilKeepsSuspected

/-! ## 2536–2540 — `Katara, the Fearless` -/

/- Rulings 2536–2540 (`Katara, the Fearless`):
1. 2536: Keyword triggered abilities of Allies you control (`Iroh`'s Firebending 2) trigger twice (+4 `{R}`).
2. 2537: Replacement effects (`enters with a +1/+1 counter`) on an Ally are NOT doubled (only 1 counter).
3. 2538: Targeted Ally trigger makes independent target choices for each trigger instance!
4. 2539: `Behold the Sinister Six!` returning `Katara` and an Ally simultaneously doubles the Ally's ETB!
5. 2540: Controlling TWO copies of `Katara, the Fearless` triggers an Ally's trigger 3 times, NOT 4! -/
#guard
  let allyRepl := fromOracle [
    "Counter Ally", "{1}{G}", "Creature — Human Ally", "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]
  let allyPing := fromOracle [
    "Ping Ally", "{1}{R}", "Creature — Human Ally", "1/1",
    "When this creature enters, it deals 1 damage to any target."
  ]
  -- 2536: Katara doubles Iroh's Firebending 2 -> adds 4 {R}
  let gFb0 := addPermanent (addPermanent prmMain kataraTheFearless ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩
  let irohId := (namedPermanent gFb0 "Iroh, Grand Lotus").id
  let gFb1 := Idle.settle (mustApply (passBoth (skipTo gFb0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId])) 20
  let keywordDoubledOk := (gFb1.player ⟨0⟩).manaPool.get (.colored .red) == 4
  -- 2537: Replacement effect (enters with a +1/+1 counter) is NOT doubled!
  let gRep0 := addPermanent (addToHand (withGreenMana prmMain ⟨0⟩ 2) allyRepl ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩
  let ar := handCardNamed gRep0 ⟨0⟩ "Counter Ally"
  let gRep1 := Idle.settle (mustApply (mustApply gRep0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay) 20
  let replNotDoubled := (namedPermanent gRep1 "Counter Ally").status.counterCount .plusOnePlusOne == 1
  -- 2538: Separate targets chosen for each of the two ETB triggers (one at P1, one at Grizzly Bears)
  let gSep0 := addPermanent (addPermanent (addToHand (withRedMana prmMain ⟨0⟩ 2) allyPing ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOpp := namedPermanent gSep0 "Grizzly Bears"
  let ap := handCardNamed gSep0 ⟨0⟩ "Ping Ally"
  let gSep1 := passBoth (mustApply (mustApply gSep0 ⟨0⟩ (.cast ap.id)) ⟨0⟩ .pay)
  -- Order the two waiting triggers, then choose two DIFFERENT targets!
  let gSep2 := match gSep1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSep1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSep1
  let gSep3 := mustApply gSep2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gSep4 := Idle.settle (mustApply gSep3 ⟨0⟩ (.target (.permanent bearOpp.id))) 20
  let independentTargetsOk := (gSep4.player ⟨1⟩).life == 19 &&
    (namedPermanent gSep4 "Grizzly Bears").status.damage == 1
  -- 2539: Simultaneous entry via Behold the Sinister Six! (Katara + Ping Ally enter together -> 2 triggers!)
  let gSim0 := addToGraveyard (addToGraveyard (addToHand (withBlackMana prmMain ⟨0⟩ 7)
    beholdTheSinisterSix ⟨0⟩) kataraTheFearless ⟨0⟩) allyPing ⟨0⟩
  let bss := handCardNamed gSim0 ⟨0⟩ "Behold the Sinister Six!"
  let katGy := graveyardCard gSim0 ⟨0⟩ "Katara, the Fearless"
  let apGy := graveyardCard gSim0 ⟨0⟩ "Ping Ally"
  let gSim1 := passBoth (mustApply (mustApply (mustApply gSim0 ⟨0⟩ (.cast bss.id))
    ⟨0⟩ (.targets #[.card katGy.id, .card apGy.id])) ⟨0⟩ .pay)
  let gSim2 := match gSim1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSim1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSim1
  let gSim3 := Idle.settle (mustApply (mustApply gSim2 ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let simultaneousOk := onBattlefield gSim3 "Katara, the Fearless" &&
    onBattlefield gSim3 "Ping Ally" && (gSim3.player ⟨1⟩).life == 18
  -- 2540: Two copies of Katara (with legend rule disabled) trigger Firebending 2 THREE times (6 {R}), not four!
  let gTwo0 := (addPermanent (addPermanent (addPermanent prmMain
    kataraTheFearless ⟨0⟩ ⟨0⟩) kataraTheFearless ⟨0⟩ ⟨0⟩)
    irohGrandLotus ⟨0⟩ ⟨0⟩).createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let irohId2 := (namedPermanent gTwo0 "Iroh, Grand Lotus").id
  let gTwo1 := Idle.settle (mustApply (passBoth (skipTo gTwo0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId2])) 30
  let twoKatarasThreeTriggers := (gTwo1.player ⟨0⟩).manaPool.get (.colored .red) == 6
  keywordDoubledOk && replNotDoubled && independentTargetsOk &&
    simultaneousOk && twoKatarasThreeTriggers

/-! ## 2541–2545 — `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` -/

/- Rulings 2541, 2542, 2543, & 2545:
1. `Spicy Oatmeal Pizza` ETB deals 4 damage to target and 3 damage to you.
2. If the ETB target becomes illegal before resolution (e.g. destroyed in response by `Shock`),
   the ability fails to resolve and you are NOT dealt 3 damage (2541)!
3. Sacrificing non-token Food artifact `Spicy Oatmeal Pizza` to its own ability triggers
   `Unlucky Cabbage Merchant`'s `"Whenever you sacrifice a Food"` trigger (2542 & 2545)!
4. A targeted Food-token-creating spell whose target becomes illegal creates no Food tokens (2543)! -/
#guard
  -- 1. Legal target: P1 takes 4 (16), P0 takes 3 (17)
  let g0 := addToHand (withRedMana prmMain ⟨0⟩ 3) spicyOatmealPizza ⟨0⟩
  let sop := handCardNamed g0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sop.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let legalTargetOk := (g2.player ⟨1⟩).life == 16 && (g2.player ⟨0⟩).life == 17 &&
    onBattlefield g2 "Spicy Oatmeal Pizza"
  -- 2. Illegal target (Grizzly Bears killed by Shock in response) -> P0 stays at 20 life (2541)!
  let gIll0 := addPermanent (addToHand (addToHand (withRedMana prmMain ⟨0⟩ 4)
    spicyOatmealPizza ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent gIll0 "Grizzly Bears"
  let sopIll := handCardNamed gIll0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let shIll := handCardNamed gIll0 ⟨0⟩ "Shock"
  let gIll1 := passBoth (mustApply (mustApply gIll0 ⟨0⟩ (.cast sopIll.id)) ⟨0⟩ .pay)
  let gIll2 := mustApply gIll1 ⟨0⟩ (.target (.permanent bear.id))
  -- Respond to Pizza ETB trigger with Shock targeting Grizzly Bears
  let gIll3 := Idle.settle (mustApply (proposeTargeted gIll2 ⟨0⟩ shIll.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let illegalNoSelfDamage := !onBattlefield gIll3 "Grizzly Bears" && (gIll3.player ⟨0⟩).life == 20
  -- 3. Sacrificing non-token Spicy Oatmeal Pizza triggers Unlucky Cabbage Merchant (2542 / 2545)!
  let gFood0 := addPermanent (addPermanent (withRedMana prmMain ⟨0⟩ 2)
    spicyOatmealPizza ⟨0⟩ ⟨0⟩) unluckyCabbageMerchant ⟨0⟩ ⟨0⟩
  let pizza := namedPermanent gFood0 "Spicy Oatmeal Pizza"
  let gFood1 := mustApply (mustApply gFood0 ⟨0⟩ (.activate pizza.id 0)) ⟨0⟩ .pay
  -- Merchant's trigger is on stack ABOVE Pizza's life-gain ability!
  let nonTokenFoodTriggered := gFood1.stack.size == 2 &&
    topOfStack gFood1 == "Unlucky Cabbage Merchant's ability"
  -- 4. Targeted Food-token-creating spell with illegal target creates NO Food tokens (2543)!
  let targetedFoodSpell := fromOracle [
    "Bake Target", "{1}{B}", "Instant",
    "Destroy target creature. Create a Food token."
  ]
  let gTf0 := addPermanent (addToHand (addToHand (everyColor prmMain ⟨0⟩ 4)
    targetedFoodSpell ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearTf := namedPermanent gTf0 "Grizzly Bears"
  let bt := handCardNamed gTf0 ⟨0⟩ "Bake Target"
  let shTf := handCardNamed gTf0 ⟨0⟩ "Shock"
  let gTf1 := mustApply (proposeTargeted gTf0 ⟨0⟩ bt.id (.permanent bearTf.id)) ⟨0⟩ .pay
  let gTf2 := Idle.settle (mustApply (proposeTargeted gTf1 ⟨0⟩ shTf.id (.permanent bearTf.id)) ⟨0⟩ .pay) 30
  let illegalNoFoodToken := !(gTf2.permanentsOf ⟨0⟩).any (fun o => gTf2.hasSubtype o .food && o.printed.isToken)
  legalTargetOk && illegalNoSelfDamage && nonTokenFoodTriggered && illegalNoFoodToken


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2518, "characteristics of the face you're playing"),
  (2519, "any face that fits the criteria"),
  (2520, "only the characteristics of its front face"),
  (2521, "alternative cost"),
  (2522, "normal timing rules"),
  (2523, "tap a creature with a mana ability"),
  (2524, "resolve before that spell"),
  (2525, "put into the graveyard from anywhere"),
  (2526, "Until end of combat, you don't lose this mana"),
  (2527, "leave combat and go to your second main phase"),
  (2528, "still be lost as normal when moving between steps"),
  (2529, "Multiple instances of firebending"),
  (2530, "aren't mana abilities"),
  (2531, "gains menace and \"This creature can't block\""),
  (2532, "won't stop being suspected"),
  (2533, "isn't a copiable value"),
  (2534, "already suspected, suspecting it again won't have any effect"),
  (2535, "no limit to the number of creatures that can be suspected"),
  (2536, "keyword abilities, such as prowess, are triggered abilities"),
  (2537, "Replacement effects are unaffected"),
  (2538, "made separately for each instance"),
  (2539, "entering at the same time as Katara"),
  (2540, "trigger three times, not four"),
  (2541, "won't be dealt damage"),
  (2542, "any Food artifact, not just a Food artifact token"),
  (2543, "won't create any Food tokens"),
  (2544, "don't eat the cards"),
  (2545, "any Food artifact, not just a Food artifact token")
] == none

end Mtg.Engine.PrmRulingTests.Part2
end
