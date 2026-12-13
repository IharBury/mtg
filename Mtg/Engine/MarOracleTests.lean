import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from MarOracleTests.lean
/-!
# Marvel Universe / Source Material Cards (MAR) Oracle rulings table invariants

Every official Gatherer judge ruling for *Source Material Cards* / *Marvel
Universe* (MAR) is recorded in `uniqueOracleRulings`. Full MAR
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MAR rulings live in `Mtg.Engine.MarOracleTests2`,
`Mtg.Engine.MarOracleTests3`, and `Mtg.Engine.Tests.MarvelUniverse`.
-/

namespace Mtg.Engine.MarRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueMarOracleRulingCount == 314
#guard uniqueMarOracleRulings.all (fun r => (marRuling r.id).id == r.id)
#guard uniqueMarOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueMarOracleRulings.filter (fun r => r.id ≥ 2912)).size == 228

end Mtg.Engine.MarRulingTests.Part1

-- Merged from MarOracleTests2.lean
/-
# Engine behavior for Marvel Universe / Source Material Cards (MAR) judge rulings (part 2)

Live `Game` checks for official Gatherer MAR Oracle rulings covering:
- `Black Panther, Wakandan King` (`2917–2920`): Mine Vibranium moving `+1/+1` counters
  with `Primal Vigor` (life gained equals counters removed, not doubled counters placed),
  creature-land targeted as both land and creature is a no-op, and illegal target aborts.
- `Captain America, First Avenger` (`2921–2922`): unattaching an Equipment as an activation
  cost, dynamic divided damage (≥ 1 per target), and partial illegal targets keeping
  the original division.
- `Comeuppance` (`2933`): preventing combat and noncombat damage from opponents' sources
  and having Comeuppance deal noncombat damage back to the creature or controller.
- `Dauthi Voidwalker` (`2938–2939`): opponent nontoken cards exiled with a void counter,
  opponent tokens still dying normally, and sacrificing to play an exiled card free.
- `Final Act` (`2956–2957`): removing all counters (including poison) from opponents and
  executing chosen modes in printed order.
- `Final Showdown` & `Three Steps Ahead` (`2962`, `2964`, `2967–2968`): Spree additional
  mode costs, printed mode order, non-targeting second mode, unchanged mana value, and
  paying Spree mode costs even when cast without paying mana cost.
- `Lorthos, the Tidemaker` (`2992–2993`): skipping controllers' next untap steps, expiry
  when already untapped, and tracking controller changes.
- `Mechanized Production` (`3000`, `3009`): winning on upkeep with eight same-name
  artifacts regardless of enchanted artifact name, and requiring all eight to be artifacts.
- `Monstrous Rage` (`3017`, `3020`, `3023`): Monster Role token (`+1/+1`, trample),
  same-player Role SBA keeping the newest timestamp, and multiple players' Roles coexisting.
-/

namespace Mtg.Engine.MarRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2917–2920 — `Black Panther, Wakandan King` -/

#guard (marRuling 2917).comment.contains "If either target is illegal"
#guard (marRuling 2918).comment.contains "Primal Vigor"
#guard (marRuling 2919).comment.contains "removed from the first permanent and put onto the second"
#guard (marRuling 2920).comment.contains "can't move counters from a permanent onto itself"

/- Rulings 2917, 2918, 2919, & 2920:
1. With `Primal Vigor` on the battlefield, moving 2 `+1/+1` counters from a Forest onto
   `Grizzly Bears` removes 2 counters from the land, puts 4 `+1/+1` counters on the Bear
   (doubled), gains only 2 life (equal to removed counters, 2918), and draws 1 card.
2. Choosing a creature-land with 2 `+1/+1` counters as BOTH target land and target creature
   moves 0 counters, gains 0 life, and draws 0 cards (2920).
3. If the target creature becomes illegal before Mine Vibranium resolves, no counters are
   removed from the land and no life/draw occurs (2917). -/
#guard
  -- 1. Primal Vigor + Mine Vibranium (2918 & 2919)
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToLibraryTop marMain mountain ⟨0⟩) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) primalVigor ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let land0 := namedPermanent g0 "Forest"
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let bp0 := namedPermanent g0 "Black Panther, Wakandan King"
  let g0 := g0.addCounters land0 .plusOnePlusOne 2
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.activate bp0.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent land0.id))
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bear0.id))
  let gRes := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let landAfter := namedPermanent gRes "Forest"
  let bearAfter := namedPermanent gRes "Grizzly Bears"
  let primalVigorOk :=
    landAfter.status.counterCount .plusOnePlusOne == 0 &&
    bearAfter.status.counterCount .plusOnePlusOne == 4 &&
    (gRes.player ⟨0⟩).life == life0 + 2 &&
    (gRes.player ⟨0⟩).hand.size == hand0 + 1
  -- 2. Creature-land targeted as both land and creature -> no-op (2920)
  let creatureLand : CardDef :=
    { (creature "Dryad Land" ManaCost.empty #[.dryad] 1 1) with
      types := #[.land, .creature] }
  let gSame0 := addPermanent (addPermanent
    (withGreenMana (addToLibraryTop marMain mountain ⟨0⟩) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) creatureLand ⟨0⟩ ⟨0⟩
  let dryad := namedPermanent gSame0 "Dryad Land"
  let bpSame := namedPermanent gSame0 "Black Panther, Wakandan King"
  let gSame0 := gSame0.addCounters dryad .plusOnePlusOne 2
  let lifeSame0 := (gSame0.player ⟨0⟩).life
  let handSame0 := (gSame0.player ⟨0⟩).hand.size
  let gSame1 := mustApply gSame0 ⟨0⟩ (.activate bpSame.id 0)
  let gSame2 := mustApply gSame1 ⟨0⟩ (.target (.permanent dryad.id))
  let gSame3 := mustApply gSame2 ⟨0⟩ (.target (.permanent dryad.id))
  let gSameRes := Idle.settle (mustApply gSame3 ⟨0⟩ .pay) 40
  let sameTargetNoOp :=
    (namedPermanent gSameRes "Dryad Land").status.counterCount .plusOnePlusOne == 2 &&
    (gSameRes.player ⟨0⟩).life == lifeSame0 &&
    (gSameRes.player ⟨0⟩).hand.size == handSame0
  -- 3. Target creature destroyed in response -> land keeps counters (2917)
  let gIll0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (withRedMana (withBlackMana
      (addToHand (addToLibraryTop marMain mountain ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let landI := namedPermanent gIll0 "Forest"
  let bearI := namedPermanent gIll0 "Grizzly Bears"
  let bpI := namedPermanent gIll0 "Black Panther, Wakandan King"
  let gIll0 := gIll0.addCounters landI .plusOnePlusOne 2
  let lifeI0 := (gIll0.player ⟨0⟩).life
  let gIll1 := mustApply gIll0 ⟨0⟩ (.activate bpI.id 0)
  let gIll2 := mustApply gIll1 ⟨0⟩ (.target (.permanent landI.id))
  let gIll3 := mustApply gIll2 ⟨0⟩ (.target (.permanent bearI.id))
  let gIll4 := mustApply gIll3 ⟨0⟩ .pay
  let gIll4 := withRedMana (withBlackMana gIll4 ⟨0⟩ 1) ⟨0⟩ 1
  let term := handCardNamed gIll4 ⟨0⟩ "Terminate"
  let gIll5 := mustApply (proposeTargeted gIll4 ⟨0⟩ term.id (.permanent bearI.id)) ⟨0⟩ .pay
  let gIllRes := Idle.settle gIll5 40
  let illegalAbortsOk :=
    (namedPermanent gIllRes "Forest").status.counterCount .plusOnePlusOne == 2 &&
    (gIllRes.player ⟨0⟩).life == lifeI0
  primalVigorOk && sameTargetNoOp && illegalAbortsOk

/-! ## 2921–2922 — `Captain America, First Avenger` -/

#guard (marRuling 2921).comment.contains "original division of damage still applies"
#guard (marRuling 2922).comment.contains "Each chosen target must receive at least 1 damage"

/- Rulings 2921 & 2922:
1. With `Sword of Fire and Ice` (MV 3) attached to `Captain America, First Avenger`,
   activating `Throw . . .` rejects assigning 0 damage to a chosen target (2922),
   accepts dividing 2 to `Grizzly Bears` and 1 to opponent `⟨1⟩`, unattaches the Sword
   as part of paying the cost, and deals 2 damage to the Bear (destroying it) and 1 to `⟨1⟩`.
2. If `Grizzly Bears` is destroyed in response before `Throw . . .` resolves, the original
   division applies: opponent `⟨1⟩` still takes only 1 damage, not 3 (2921). -/
#guard
  let g0 := addPermanent (addPermanent (withRedMana marMain ⟨0⟩ 4)
    captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cap := namedPermanent g0 "Captain America, First Avenger"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 swordOfFireAndIce cap ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  -- Reject assigning 0 damage to a target (2922)
  let gAct := mustApply g0 ⟨0⟩ (.activate cap.id 0)
  let zeroRejected := !(gAct.apply ⟨0⟩ (.divideDamage #[(.permanent bear.id, 3), (.player ⟨1⟩, 0)])).isOk
  -- Valid division: 2 to Bear, 1 to opponent
  let gDiv := mustApply gAct ⟨0⟩ (.divideDamage #[(.permanent bear.id, 2), (.player ⟨1⟩, 1)])
  let gPaid := mustApply gDiv ⟨0⟩ .pay
  let gPaid := match gPaid.pending with
    | .resolutionChoice p _ =>
      let sw := namedPermanent gPaid "Sword of Fire and Ice"
      mustApply gPaid p (.choosePermanents #[sw.id])
    | _ => gPaid
  let gRes := Idle.settle gPaid 40
  let swordNow := namedPermanent gRes "Sword of Fire and Ice"
  let throwOk :=
    swordNow.attachedTo.isNone &&
    !onBattlefield gRes "Grizzly Bears" &&
    (gRes.player ⟨1⟩).life == oppLife0 - 1
  -- Ruling 2921: Bear destroyed in response -> opponent still takes only 1 damage
  let gB0 := addPermanent (addPermanent
    (withRedMana (withBlackMana (addToHand marMain terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 6)
    captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let capB := namedPermanent gB0 "Captain America, First Avenger"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let gB0 := addAttachedAura gB0 swordOfFireAndIce capB ⟨0⟩ ⟨0⟩
  let oppLifeB0 := (gB0.player ⟨1⟩).life
  let gB1 := mustApply (mustApply gB0 ⟨0⟩ (.activate capB.id 0)) ⟨0⟩
    (.divideDamage #[(.permanent bearB.id, 2), (.player ⟨1⟩, 1)])
  let gB2 := mustApply gB1 ⟨0⟩ .pay
  let gB2 := match gB2.pending with
    | .resolutionChoice p _ =>
      let sw := namedPermanent gB2 "Sword of Fire and Ice"
      mustApply gB2 p (.choosePermanents #[sw.id])
    | _ => gB2
  let termB := handCardNamed gB2 ⟨0⟩ "Terminate"
  let gB3 := mustApply (proposeTargeted gB2 ⟨0⟩ termB.id (.permanent bearB.id)) ⟨0⟩ .pay
  let gBRes := Idle.settle gB3 40
  let partialIllegalOk :=
    !onBattlefield gBRes "Grizzly Bears" &&
    (gBRes.player ⟨1⟩).life == oppLifeB0 - 1
  -- CR 601.2b / Ruling 2922: With both MV 3 and MV 1 Equipment attached, choosing the MV 1
  -- Equipment locks the division total to 1 (rejecting 3) and unattaches ONLY the MV 1 Equipment.
  let shortBlade : CardDef := equipment "Short Blade" (ManaCost.ofGeneric 1) "" (ManaCost.ofGeneric 1)
  let gM0 := addPermanent (withRedMana marMain ⟨0⟩ 4) captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩
  let capM := namedPermanent gM0 "Captain America, First Avenger"
  let gM0 := addAttachedAura (addAttachedAura gM0 swordOfFireAndIce capM ⟨0⟩ ⟨0⟩) shortBlade capM ⟨0⟩ ⟨0⟩
  let blade := namedPermanent gM0 "Short Blade"
  let oppLifeM0 := (gM0.player ⟨1⟩).life
  let gM1 := mustApply gM0 ⟨0⟩ (.activate capM.id 0)
  let gM2 := mustApply gM1 ⟨0⟩ (.choosePermanents #[blade.id])
  let threeRejectedForMv1 := !(gM2.apply ⟨0⟩ (.divideDamage #[(.player ⟨1⟩, 3)])).isOk
  let gM3 := mustApply gM2 ⟨0⟩ (.divideDamage #[(.player ⟨1⟩, 1)])
  let gMRes := Idle.settle (mustApply gM3 ⟨0⟩ .pay) 40
  let multiEquipOk :=
    threeRejectedForMv1 &&
    (namedPermanent gMRes "Short Blade").attachedTo.isNone &&
    (namedPermanent gMRes "Sword of Fire and Ice").attachedTo == some capM.id &&
    (gMRes.player ⟨1⟩).life == oppLifeM0 - 1
  zeroRejected && throwOk && partialIllegalOk && multiEquipOk

/-! ## 2933 — `Comeuppance` -/

#guard (marRuling 2933).comment.contains "Comeuppance (not the original source) deals damage"

/- Ruling 2933:
1. Noncreature source (`Lightning Bolt` cast by opponent `⟨1⟩` at `⟨0⟩`): damage to `⟨0⟩`
   is prevented and `Comeuppance` deals 3 damage to opponent `⟨1⟩`.
2. Creature source (`Rumbling Baloth` 4/4 attacking `⟨0⟩`): combat damage to `⟨0⟩` is
   prevented and `Comeuppance` deals 4 noncombat damage back to `Rumbling Baloth` (destroying it). -/
#guard
  -- 1. Noncreature spell damage prevented and reflected to spell's controller
  let g0 := withWhiteMana (addToHand marMain comeuppance ⟨0⟩) ⟨0⟩ 4
  let com := handCardNamed g0 ⟨0⟩ "Comeuppance"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast com.id)) ⟨0⟩ .pay) 30
  let g1 := withRedMana (addToHand g1 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let g1 := mustApply g1 ⟨0⟩ .pass
  let bolt := handCardNamed g1 ⟨1⟩ "Lightning Bolt"
  let myLife0 := (g1.player ⟨0⟩).life
  let oppLife0 := (g1.player ⟨1⟩).life
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay) 30
  let noncreatureOk :=
    (g2.player ⟨0⟩).life == myLife0 &&
    (g2.player ⟨1⟩).life == oppLife0 - 3
  -- 2. Attacking creature combat damage prevented and dealt back to that creature
  let gC0 := addPermanent marMain rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOppTurn := skipTo gC0 .beginningOfCombat 120
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .beginningOfCombat 120
    else gOppTurn
  let gC1 := withWhiteMana (addToHand gOppTurn comeuppance ⟨0⟩) ⟨0⟩ 4
  let gC1 := mustApply gC1 ⟨1⟩ .pass
  let comC := handCardNamed gC1 ⟨0⟩ "Comeuppance"
  let gC2 := Idle.settle (mustApply (mustApply gC1 ⟨0⟩ (.cast comC.id)) ⟨0⟩ .pay) 30
  let gC3 := passBoth gC2
  let baloth := namedPermanent gC3 "Rumbling Baloth"
  let myLifeC0 := (gC3.player ⟨0⟩).life
  let gC4 := mustApply gC3 ⟨1⟩ (.declareAttackers #[baloth.id])
  let gC5 := passBoth gC4
  let gC6 := mustApply gC5 ⟨0⟩ (.declareBlockers #[])
  let gCRes := Idle.settle (passBoth gC6) 40
  let creatureCombatOk :=
    (gCRes.player ⟨0⟩).life == myLifeC0 &&
    !onBattlefield gCRes "Rumbling Baloth"
  -- 3. CR 104.4b: Two Comeuppances reflecting noncreature damage back and forth end in a draw
  let gD0 := withWhiteMana (addToHand marMain comeuppance ⟨0⟩) ⟨0⟩ 4
  let com0 := handCardNamed gD0 ⟨0⟩ "Comeuppance"
  let gD1 := Idle.settle (mustApply (mustApply gD0 ⟨0⟩ (.cast com0.id)) ⟨0⟩ .pay) 30
  let gD1 := withWhiteMana (withRedMana (addToHand (addToHand gD1 comeuppance ⟨1⟩) lightningBolt ⟨1⟩) ⟨1⟩ 1) ⟨1⟩ 4
  let gD1 := mustApply gD1 ⟨0⟩ .pass
  let com1 := handCardNamed gD1 ⟨1⟩ "Comeuppance"
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨1⟩ (.cast com1.id)) ⟨1⟩ .pay) 30
  let gD2 := mustApply gD2 ⟨0⟩ .pass
  let boltD := handCardNamed gD2 ⟨1⟩ "Lightning Bolt"
  let gDRes := Idle.settle (mustApply (proposeTargeted gD2 ⟨1⟩ boltD.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  let twoComeuppanceDrawOk := gDRes.over && gDRes.result == some .draw
  noncreatureOk && creatureCombatOk && twoComeuppanceDrawOk

/-! ## 2938–2939 — `Dauthi Voidwalker` -/

#guard (marRuling 2938).comment.contains "Tokens still die while Dauthi Voidwalker is on the battlefield"
#guard (marRuling 2939).comment.contains "nontoken creatures your opponents own won't die"

/- Rulings 2938 & 2939:
1. Destroying opponent's nontoken `Grizzly Bears` while `⟨0⟩` controls `Dauthi Voidwalker`
   exiles it with a void counter instead of putting it into `⟨1⟩`'s graveyard (2939).
2. Destroying opponent's creature token still puts it into `⟨1⟩`'s graveyard (tokens die, 2938)
   and does NOT exile it with a void counter.
3. Activating `Dauthi Voidwalker`'s sacrifice ability lets `⟨0⟩` cast the exiled
   `Grizzly Bears` this turn without paying its mana cost. -/
#guard
  let g0 := addPermanent (addPermanent
    (withBlackMana (withRedMana (addToHand (addToHand marMain terminate ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4)
    dauthiVoidwalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  -- Create a 1/1 token for opponent
  let tokDef : CardDef := creature "Goblin" ManaCost.empty #[.goblin] 1 1
  let (g0, _) := g0.createToken ⟨1⟩ tokDef
  let bear := namedPermanent g0 "Grizzly Bears"
  let tok := namedPermanent g0 "Goblin"
  -- Destroy nontoken Bear -> exiled with void counter (2939)
  let t1 := handCardNamed g0 ⟨0⟩ "Terminate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ t1.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let exBears := exiledCopies g1 "Grizzly Bears"
  let nontokenExiledWithVoid :=
    exBears.size == 1 &&
    exBears[0]!.status.counterCount .void == 1 &&
    (g1.player ⟨1⟩).graveyard.isEmpty
  -- Destroy opponent's token -> dies normally, NOT exiled with void counter (2938)
  let t2 := handCardNamed g1 ⟨0⟩ "Terminate"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ t2.id (.permanent tok.id)) ⟨0⟩ .pay) 30
  let tokenNotExiled := (exiledCopies g2 "Goblin").isEmpty && !onBattlefield g2 "Goblin"
  -- Activate Dauthi Voidwalker ({T}, Sacrifice) -> cast exiled Grizzly Bears for free!
  let dv := namedPermanent g2 "Dauthi Voidwalker"
  let g3 := mustApply g2 ⟨0⟩ (.activate dv.id 0)
  let g3 := Idle.settle g3 30
  let g3 := match g3.pending with
    | .resolutionChoice p _ => mustApply g3 p (.choosePermanents #[exBears[0]!.id])
    | _ => g3
  let g3 := Idle.settle g3 30
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.cast exBears[0]!.id)) 30
  let castExiledFreeOk :=
    onBattlefield g4 "Grizzly Bears" &&
    (namedPermanent g4 "Grizzly Bears").controller == some ⟨0⟩
  nontokenExiledWithVoid && tokenNotExiled && castExiledFreeOk

/-! ## 2956–2957 — `Final Act` -/

#guard (marRuling 2956).comment.contains "poison counters"
#guard (marRuling 2957).comment.contains "perform the actions in the order written"

/- Rulings 2956 & 2957:
Casting `Final Act` with modes 0 (destroy all creatures), 3 (exile all graveyards), and
4 (each opponent loses all counters) destroys creatures first, then exiles all graveyards
(exiling the just-destroyed creature!), and removes all poison counters from opponent `⟨1⟩`. -/
#guard
  let g0 := addPermanent (withBlackMana (addToHand marMain finalAct ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := g0.record (GameEvent.poisoned g0.turnNumber ⟨1⟩ 4 (cause := .oneShotEffect none none none))
  let fa := handCardNamed g0 ⟨0⟩ "Final Act"
  let g1 := mustApply g0 ⟨0⟩ (.cast fa.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 3)) ⟨0⟩ (.chooseMode 4)
  let g2 := if g2.pending == .chooseMode ⟨0⟩ then mustApply g2 ⟨0⟩ .decline else g2
  let gRes := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" &&
    (exiledCopies gRes "Grizzly Bears").size == 1 &&
    (gRes.player ⟨1⟩).graveyard.isEmpty &&
    (gRes.player ⟨1⟩).poison == 0

/-! ## 2962, 2964, 2967–2968 — `Final Showdown` & `Three Steps Ahead` (Spree) -/

#guard (marRuling 2962).comment.contains "without paying its mana cost"
#guard (marRuling 2964).comment.contains "follow the instructions in the order they are written"
#guard (marRuling 2967).comment.contains "mana value of a spell with spree"
#guard (marRuling 2968).comment.contains "second mode of Final Showdown doesn't target"

/- Rulings 2964, 2967, & 2968:
1. `Final Showdown` has MV 1 and `Three Steps Ahead` has MV 1 (2967).
2. Casting `Final Showdown` choosing all three modes (`+{1}`, `+{1}`, `+{3}{W}{W}` plus base `{W}` = 8 mana):
   - Mode 0 strips all abilities from all creatures (including an opponent's indestructible creature).
   - Mode 1 does NOT target (chosen on resolution, 2968) and grants indestructible to your creature
     AFTER mode 0 (printed order, 2964).
   - Mode 2 destroys all creatures: opponent's creature dies while your chosen creature survives!
3. Casting `Three Steps Ahead` without paying its mana cost (via `exilePlayPermission` free cast)
   still requires paying the chosen Spree mode cost (`{2}` for mode 2: draw 2, discard 1, 2962). -/
#guard
  let mvOk := finalShowdown.manaValue == 1 && threeStepsAhead.manaValue == 1
  let indesBear : CardDef :=
    { grizzlyBears with name := "Indestructible Bear", keywords := #[Keyword.indestructible] }
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand marMain finalShowdown ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) indesBear ⟨1⟩ ⟨1⟩
  let fs := handCardNamed g0 ⟨0⟩ "Final Showdown"
  let myBear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast fs.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 2)
  let g2 := if g2.pending == .chooseMode ⟨0⟩ then mustApply g2 ⟨0⟩ .decline else g2
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := passBoth g3
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p (.choosePermanents #[myBear.id])
    | _ => g4
  let gRes := Idle.settle g5 40
  let spreeOrderOk :=
    onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Indestructible Bear" &&
    (gRes.player ⟨0⟩).manaPool.total == 0
  -- Ruling 2962: Free cast of Three Steps Ahead (via Dauthi Voidwalker) still charges Spree mode cost ({2})
  let gFree0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop marMain mountain ⟨0⟩)
    mountain ⟨0⟩) mountain ⟨0⟩) dauthiVoidwalker ⟨0⟩ ⟨0⟩
  let (gFree0, tsaObj) := gFree0.allocObject threeStepsAhead ⟨1⟩ .exile none
  let gFree0 := gFree0.addCounters tsaObj .void 1
  let dvF := namedPermanent gFree0 "Dauthi Voidwalker"
  let gFree1 := Idle.settle (mustApply gFree0 ⟨0⟩ (.activate dvF.id 0)) 30
  let gFree1 := match gFree1.pending with
    | .resolutionChoice p _ => mustApply gFree1 p (.choosePermanents #[tsaObj.id])
    | _ => gFree1
  let gFree1 := Idle.settle gFree1 30
  let gFreeNoMana := mustApply (mustApply gFree1 ⟨0⟩ (.cast tsaObj.id)) ⟨0⟩ (.chooseMode 2)
  let gFreeNoMana := if gFreeNoMana.pending == .chooseMode ⟨0⟩ then mustApply gFreeNoMana ⟨0⟩ .decline else gFreeNoMana
  let gFreeReversed := mustApply gFreeNoMana ⟨0⟩ .pay
  let reversedWithoutSpreeCost := gFreeReversed.stack.isEmpty && (exiledCopies gFreeReversed "Three Steps Ahead").size == 1
  let gFreeWith2 := withBlueMana gFreeNoMana ⟨0⟩ 2
  let gFreePaid := mustApply gFreeWith2 ⟨0⟩ .pay
  let freeCastSpreeOk := reversedWithoutSpreeCost && !gFreePaid.stack.isEmpty && (gFreePaid.player ⟨0⟩).manaPool.total == 0
  mvOk && spreeOrderOk && freeCastSpreeOk

/-! ## 2992–2993 — `Lorthos, the Tidemaker` -/

#guard (marRuling 2992).comment.contains "untapped at the time its controller's next untap step begins"
#guard (marRuling 2993).comment.contains "changes controllers before its old controller's next untap step"

/- Rulings 2992 & 2993:
1. When `Lorthos, the Tidemaker` attacks and you pay `{8}` targeting opponent's creature,
   it taps and does NOT untap during opponent's next untap step, then untaps on the turn after.
2. If the affected creature is already untapped when its controller's untap step arrives,
   the "doesn't untap" effect expires and does not linger to a later turn (2992).
3. If the affected creature changes controllers before its old controller's untap step,
   it instead skips its NEW controller's next untap step (2993). -/
#guard
  -- 1. Skips opponent's next untap step
  let g0 := addPermanent (addPermanent marMain
    lorthosTheTidemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let lorth := namedPermanent g0 "Lorthos, the Tidemaker"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let g1 := withBlueMana g1 ⟨0⟩ 8
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[lorth.id])
  let g3 := match g2.pending with
    | .chooseTargets p => mustApply g2 p (.targets #[.permanent bear.id])
    | _ => g2
  let g4 := passBoth g3
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p .accept
    | _ => g4
  let g5 := match g5.pending with
    | .activateManaAbilities p => mustApply g5 p .pay
    | _ => g5
  let g5 := match g5.pending with
    | .chooseTargets p => mustApply g5 p (.targets #[.permanent bear.id])
    | _ => g5
  let g6 := Idle.settle g5 40
  let tappedAfterTrigger := (namedPermanent g6 "Grizzly Bears").status.tapped
  -- Advance to opponent's precombat main -> Bear is STILL tapped!
  let gOppMain := skipTo g6 .precombatMain 120
  let gOppMain :=
    if gOppMain.activePlayer == ⟨0⟩ then skipTo (passBoth gOppMain) .precombatMain 120
    else gOppMain
  let stayedTappedOnOppTurn := (namedPermanent gOppMain "Grizzly Bears").status.tapped
  -- Advance to opponent's NEXT turn -> Bear now untaps!
  let gMyNext := skipTo (passBoth gOppMain) .precombatMain 120
  let gMyNext :=
    if gMyNext.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext) .precombatMain 120
    else gMyNext
  let gOppNext := skipTo (passBoth gMyNext) .precombatMain 120
  let gOppNext :=
    if gOppNext.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext) .precombatMain 120
    else gOppNext
  let untappedTurnAfter := !(namedPermanent gOppNext "Grizzly Bears").status.tapped
  -- 2. Ruling 2992: if untapped before opponent's untap step, effect expires
  let bear6 := namedPermanent g6 "Grizzly Bears"
  let gUntapEarly := g6.untapPermanent bear6
  let gOppMain2 := skipTo gUntapEarly .precombatMain 120
  let gOppMain2 :=
    if gOppMain2.activePlayer == ⟨0⟩ then skipTo (passBoth gOppMain2) .precombatMain 120
    else gOppMain2
  let bearOpp2 := namedPermanent gOppMain2 "Grizzly Bears"
  let gTapLater := gOppMain2.becomeTapped bearOpp2
  let gMyNext2 := skipTo (passBoth gTapLater) .precombatMain 120
  let gMyNext2 :=
    if gMyNext2.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext2) .precombatMain 120
    else gMyNext2
  let gOppNext2 := skipTo (passBoth gMyNext2) .precombatMain 120
  let gOppNext2 :=
    if gOppNext2.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext2) .precombatMain 120
    else gOppNext2
  let expiredWhenUntapped := !(namedPermanent gOppNext2 "Grizzly Bears").status.tapped
  tappedAfterTrigger && stayedTappedOnOppTurn && untappedTurnAfter && expiredWhenUntapped

/-! ## 3000, 3009 — `Mechanized Production` -/

#guard (marRuling 3000).comment.contains "All eight of the permanents sharing a name must be artifacts"
#guard (marRuling 3009).comment.contains "don't have to have the same name as the enchanted artifact"

/- Rulings 3000 & 3009:
1. Enchanting `Horn of Greed` while controlling eight `Treasure` artifact tokens wins the
   game when `Mechanized Production`'s upkeep trigger resolves, even though the enchanted
   artifact is not a Treasure (3009).
2. Controlling seven `Treasure` artifact tokens plus one nonartifact permanent named
   `Treasure` does NOT win the game (3000). -/
#guard
  let treasureDef : CardDef := artifact "Treasure" ManaCost.empty "" (subtypes := #[.treasure])
  let nonArtifactTreasure : CardDef := creature "Treasure" ManaCost.empty #[] 1 1
  -- Case 1: 8 Treasure artifacts + Mechanized Production on Horn of Greed -> win! (3009)
  let gWin0 := addPermanent marMain hornOfGreed ⟨0⟩ ⟨0⟩
  let horn := namedPermanent gWin0 "Horn of Greed"
  let gWin0 := addAttachedAura gWin0 mechanizedProduction horn ⟨0⟩ ⟨0⟩
  let gWin0 := (List.range 8).foldl (fun acc _ => (acc.createToken ⟨0⟩ treasureDef).1) gWin0
  let gWinUp := skipTo (passBoth gWin0) .upkeep 120
  let gWinUp := if gWinUp.activePlayer == ⟨1⟩ then skipTo (passBoth gWinUp) .upkeep 120 else gWinUp
  let gWinRes := Idle.settle gWinUp 40
  let winsWith8OtherArtifacts := gWinRes.over && !(gWinRes.player ⟨0⟩).lost
  -- Case 2: 7 Treasure artifacts + 1 nonartifact creature named "Treasure" -> no win! (3000)
  let gNoWin0 := addPermanent (addPermanent marMain hornOfGreed ⟨0⟩ ⟨0⟩) nonArtifactTreasure ⟨0⟩ ⟨0⟩
  let horn2 := namedPermanent gNoWin0 "Horn of Greed"
  let gNoWin0 := addAttachedAura gNoWin0 mechanizedProduction horn2 ⟨0⟩ ⟨0⟩
  let gNoWin0 := (List.range 7).foldl (fun acc _ => (acc.createToken ⟨0⟩ treasureDef).1) gNoWin0
  let gNoWinUp := skipTo (passBoth gNoWin0) .upkeep 120
  let gNoWinUp := if gNoWinUp.activePlayer == ⟨1⟩ then skipTo (passBoth gNoWinUp) .upkeep 120 else gNoWinUp
  let gNoWinRes := Idle.settle gNoWinUp 40
  let needsAll8Artifacts := !gNoWinRes.over
  winsWith8OtherArtifacts && needsAll8Artifacts

/-! ## 3017, 3020, 3023 — `Monstrous Rage` (Monster Role token & Role SBA) -/

#guard (marRuling 3017).comment.contains "multiple Roles attached to it if each one is controlled by a different player"
#guard (marRuling 3020).comment.contains "most recent timestamp is put into its owner's graveyard"
#guard (marRuling 3023).comment.contains "Roles are colorless enchantment tokens"

/- Rulings 3017, 3020, & 3023:
1. Casting `Monstrous Rage` on `Grizzly Bears` gives `+2/+0` until EOT plus a colorless
   Monster Role Aura token (`+1/+1` and trample): Bear becomes 5/3 with trample (3023).
2. Casting a second `Monstrous Rage` from the SAME player `⟨0⟩` creates a second Monster Role;
   the Role SBA (CR 704.5z) puts the older Role into its owner's graveyard, leaving only ONE
   Role attached to Bear (Bear becomes 7/3 this turn, not 8/4, 3020).
3. Opponent `⟨1⟩` casting `Monstrous Rage` on the same Bear creates a Monster Role controlled
   by `⟨1⟩`; BOTH Roles remain attached because they have different controllers (3017). -/
#guard
  let g0 := addPermanent
    (withRedMana (addToHand (addToHand marMain monstrousRage ⟨0⟩) monstrousRage ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let mr1 := handCardNamed g0 ⟨0⟩ "Monstrous Rage"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ mr1.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let roles1 := g1.battlefield.filter (fun o => o.attachedTo == some bear.id && g1.hasSubtype o .role)
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let firstRoleOk :=
    roles1.size == 1 &&
    (g1.colors roles1[0]!).isColorless &&
    g1.hasType roles1[0]! .enchantment &&
    g1.hasSubtype roles1[0]! .aura &&
    g1.power bear1 == 5 && g1.toughness bear1 == 3 &&
    (g1.currentKeywords bear1).any (· == Keyword.trample)
  -- Second Monstrous Rage by same player ⟨0⟩ -> Role SBA removes older Role (3020)
  let mr2 := handCardNamed g1 ⟨0⟩ "Monstrous Rage"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mr2.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let roles2 := g2.battlefield.filter (fun o => o.attachedTo == some bear.id && g2.hasSubtype o .role)
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let samePlayerSbaOk :=
    roles2.size == 1 &&
    roles2[0]!.id != roles1[0]!.id &&
    g2.power bear2 == 7 && g2.toughness bear2 == 3
  -- Opponent ⟨1⟩ casts Monstrous Rage on the same Bear -> both Roles coexist (3017)
  let g2Opp := withRedMana (addToHand g2 monstrousRage ⟨1⟩) ⟨1⟩ 2
  let g2Opp := mustApply g2Opp ⟨0⟩ .pass
  let mr3 := handCardNamed g2Opp ⟨1⟩ "Monstrous Rage"
  let g3 := Idle.settle (mustApply (proposeTargeted g2Opp ⟨1⟩ mr3.id (.permanent bear.id)) ⟨1⟩ .pay) 30
  let roles3 := g3.battlefield.filter (fun o => o.attachedTo == some bear.id && g3.hasSubtype o .role)
  let bear3 := namedPermanent g3 "Grizzly Bears"
  let diffPlayerCoexistOk :=
    roles3.size == 2 &&
    g3.power bear3 == 10 && g3.toughness bear3 == 4
  firstRoleOk && samePlayerSbaOk && diffPlayerCoexistOk

end Mtg.Engine.MarRulingTests.Part2

-- Merged from MarOracleTests3.lean
/-
# Engine behavior for Marvel Universe / Source Material Cards (MAR) judge rulings (part 3)

Live `Game` checks for official Gatherer MAR Oracle rulings covering:
- `Mystic Confluence` (`3027–3028`): repeatable mode selection (`allowRepeat`), printed
  mode order, and full fizzle when all chosen targets become illegal.
- `Nine Lives` (`3041`, `3043–3045`): damage prevention + incarnation counters,
  unpreventable damage still adding counters, CR 603.8 state trigger deduplication on stack
  and re-triggering if removed, and losing the game when it leaves the battlefield.
- `Opposition Agent` (`3049`, `3051`, `3053`): controlling opponent during library search,
  exiling found cards instead of putting them in hand, and casting them with off-color mana.
- `Primal Vigor` (`3059–3060`): symmetric doubling for ALL players' tokens and `+1/+1`
  counters, including creatures entering with counters.
- `Ravenous Tyrannosaurus` (`3062–3064`): Devour 3 and excess damage dealt to target
  creature's controller ignoring indestructible.
- `Reanimate` (`3068–3069`): losing life equal to the graveyard card's mana value even
  when a Clone copies a higher-MV permanent on the battlefield.
- `Savage Beating` (`3085`): combat-only timing, Entwine choosing both modes, and
  creating an additional combat phase directly after the current combat phase.
- `Saw in Half` (`3091–3093`): LKI power/toughness halved rounded up, and zero tokens
  created when target is indestructible or exiled by `Rest in Peace`.
- `Skithiryx, the Blight Dragon` (`3096–3097`, `3099–3100`, `3102`): Infect `-1 / -1`
  counters on creatures, poison counters on players, 10-poison SBA loss, and Regenerate.
- `Sundering Growth` (`3108`, `3111`): destroy artifact/enchantment + non-targeting
  populate, and no populate if target becomes illegal.
- `Unnatural Growth` (`3134–3135`): beginning-of-combat P/T doubling stacking with
  multiple copies.
- `Winds of Change` (`3137`): each player shuffles hand into library and draws that many.
- `Wolverine, Best There Is` (`3138–3139`): damage doubling, Regenerate, and end-step
  `+1/+1` counter when Wolverine dealt damage to another creature.
-/

namespace Mtg.Engine.MarRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 3027–3028 — `Mystic Confluence` (repeatable modes) -/

#guard (marRuling 3027).comment.contains "all of the targets become illegal"
#guard (marRuling 3028).comment.contains "follow the instructions in the order they are written"

/- Rulings 3027 & 3028:
1. Choosing mode 2 ("Draw a card") three times draws 3 cards.
2. Choosing mode 1 (return target creature) + mode 2 + mode 2: if target creature is
   destroyed in response, `Mystic Confluence` fizzles and draws 0 cards (3027). -/
#guard
  -- 1. Mode 2 chosen three times -> draw 3 cards
  let g0 := (List.range 5).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withBlueMana (addToHand marMain3 mysticConfluence ⟨0⟩) ⟨0⟩ 5)
  let mc := handCardNamed g0 ⟨0⟩ "Mystic Confluence"
  let g1 := mustApply g0 ⟨0⟩ (.cast mc.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)
  let gRes := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let drawThreeOk := (gRes.player ⟨0⟩).hand.size == 3
  -- 2. Mode 1 + mode 2 + mode 2 fizzles when target creature is destroyed in response (3027)
  let gF0 := addPermanent (List.range 5 |>.foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withBlueMana (withBlackMana (withRedMana
      (addToHand (addToHand marMain3 mysticConfluence ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 5))
    grizzlyBears ⟨1⟩ ⟨1⟩
  let mcF := handCardNamed gF0 ⟨0⟩ "Mystic Confluence"
  let bearF := namedPermanent gF0 "Grizzly Bears"
  let gF1 := mustApply (mustApply (mustApply (mustApply gF0 ⟨0⟩ (.cast mcF.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)
  let gF2 := mustApply (mustApply gF1 ⟨0⟩ (.target (.permanent bearF.id))) ⟨0⟩ .pay
  let termF := handCardNamed gF2 ⟨0⟩ "Terminate"
  let gF3 := mustApply (proposeTargeted gF2 ⟨0⟩ termF.id (.permanent bearF.id)) ⟨0⟩ .pay
  let gFRes := Idle.settle gF3 40
  let fizzleDrawsZero := (gFRes.player ⟨0⟩).hand.isEmpty
  drawThreeOk && fizzleDrawsZero

/-! ## 3041, 3044–3045 — `Nine Lives` (state trigger & unpreventable damage) -/

#guard (marRuling 3041).comment.contains "can't be prevented, you still put an incarnation counter"
#guard (marRuling 3044).comment.contains "won't trigger again"
#guard (marRuling 3045).comment.contains "no matter how it leaves the battlefield"

/- Rulings 3041, 3044, & 3045:
1. Damage dealt to you by `Lightning Bolt` is prevented and puts 1 incarnation counter on
   `Nine Lives`.
2. Unpreventable damage (`cantBePrevented := true`) still deals damage AND still puts an
   incarnation counter on `Nine Lives` (3041).
3. Reaching 9 incarnation counters queues the state trigger once; adding a 10th counter
   while that trigger is on the stack does NOT queue a second trigger (3044).
4. Resolving the exile trigger causes `Nine Lives` to leave the battlefield and you lose
   the game (3045). -/
#guard
  let g0 := addPermanent (withRedMana (addToHand marMain3 lightningBolt ⟨1⟩) ⟨1⟩ 3)
    nineLives ⟨0⟩ ⟨0⟩
  let g0 := mustApply g0 ⟨0⟩ .pass
  let life0 := (g0.player ⟨0⟩).life
  let bolt := handCardNamed g0 ⟨1⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  let nl1 := namedPermanent g1 "Nine Lives"
  let preventedAndCounted :=
    (g1.player ⟨0⟩).life == life0 &&
    nl1.status.counterCount .incarnation == 1
  -- Unpreventable damage still adds an incarnation counter (3041)
  let gUnp := g1.dealDamageToPlayer ⟨0⟩ 2 (preventable := false) (source := some nl1)
  let nlUnp := namedPermanent gUnp "Nine Lives"
  let unpreventableStillCounts :=
    (gUnp.player ⟨0⟩).life == life0 - 2 &&
    nlUnp.status.counterCount .incarnation == 2
  -- Put 7 more incarnation counters (total 9) -> state trigger queues once!
  let g9 := (gUnp.addCounters nlUnp .incarnation 7).receivePriority ⟨0⟩
  let stackAfter9 := g9.stack.size
  -- Put 10th incarnation counter while trigger is still on stack -> NO second trigger (3044)
  let nl9 := namedPermanent g9 "Nine Lives"
  let g10 := (g9.addCounters nl9 .incarnation 1).receivePriority ⟨0⟩
  let noDuplicateOnStack := stackAfter9 == 1 && g10.stack.size == 1
  -- Let exile trigger and leaves-battlefield trigger resolve -> player ⟨0⟩ loses (3045)
  let gEnd := Idle.settle g10 40
  let lostOnLeave := gEnd.over && (gEnd.player ⟨0⟩).lost
  preventedAndCounted && unpreventableStillCounts && noDuplicateOnStack && lostOnLeave

/-! ## 3051, 3053 — `Opposition Agent` -/

#guard (marRuling 3051).comment.contains "cards found in the search will be exiled"
#guard (marRuling 3053).comment.contains "make all choices and decisions for that player"

/- Rulings 3051 & 3053:
While `⟨0⟩` controls `Opposition Agent`, opponent `⟨1⟩` casts `Steelshaper's Gift` (search
for an Equipment card). `⟨0⟩` makes the search choice (3053), finds `Sword of Fire and Ice`
in `⟨1⟩`'s library, exiles it instead of putting it in `⟨1⟩`'s hand (3051), and `⟨0⟩` can
cast `Sword of Fire and Ice` from exile spending any color of mana. -/
#guard
  let g0 := addPermanent (addToHand marMain3 steelshapersGift ⟨1⟩)
    oppositionAgent ⟨0⟩ ⟨0⟩
  -- Move to opponent ⟨1⟩'s main phase so they can cast sorcery Steelshaper's Gift
  let gOpp := skipTo g0 .precombatMain 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120
    else gOpp
  let gOpp := addToLibraryTop (withWhiteMana gOpp ⟨1⟩ 2) swordOfFireAndIce ⟨1⟩
  let gift := handCardNamed gOpp ⟨1⟩ "Steelshaper's Gift"
  let gCast := passBoth (mustApply (mustApply gOpp ⟨1⟩ (.cast gift.id)) ⟨1⟩ .pay)
  -- Player ⟨0⟩ (controller of Opposition Agent) must answer the search prompt! (3053)
  let agentControlsSearch :=
    match gCast.pending with
    | .resolutionChoice p _ => p == ⟨0⟩
    | _ => false
  let swInLib := (gCast.objects.find? (fun o => o.name == "Sword of Fire and Ice" && o.zone == .library ⟨1⟩)).get!
  let gPicked := Idle.settle (mustApply gCast ⟨0⟩ (.choosePermanents #[swInLib.id])) 40
  let exiledSw := exiledCopies gPicked "Sword of Fire and Ice"
  let oppHandHasSword := (gPicked.handObjects ⟨1⟩).any (·.name == "Sword of Fire and Ice")
  let exiledNotInHand := exiledSw.size == 1 && !oppHandHasSword
  -- Move back to ⟨0⟩'s main phase and cast Sword of Fire and Ice from exile using red mana
  let gMyMain := skipTo gPicked .precombatMain 120
  let gMyMain :=
    if gMyMain.activePlayer == ⟨1⟩ then skipTo (passBoth gMyMain) .precombatMain 120
    else gMyMain
  let gMyMain := withRedMana gMyMain ⟨0⟩ 3
  let gCastSw := Idle.settle (mustApply (mustApply gMyMain ⟨0⟩ (.cast exiledSw[0]!.id)) ⟨0⟩ .pay) 40
  let agentCanCastExiled :=
    onBattlefield gCastSw "Sword of Fire and Ice" &&
    (namedPermanent gCastSw "Sword of Fire and Ice").controller == some ⟨0⟩
  let lastSearch (g : Game) : Option (PlayerId × PlayerId × Array ObjectId) :=
    g.events.findSomeRev? fun e =>
      match e.change with
      | .rules (.player (.searched searcher libOwner found)) => some (searcher, libOwner, found)
      | _ => none
  -- Both finding and declining under Opposition Agent record `⟨1⟩` (the searching opponent)
  -- as the searcher, not `⟨0⟩` (the controller making choices for them) (CR 701.23 / ruling 3053).
  let foundEventOk := lastSearch gPicked == some (⟨1⟩, ⟨1⟩, #[swInLib.id])
  let gDeclined := Idle.settle (mustApply gCast ⟨0⟩ .decline) 40
  let declineEventOk := lastSearch gDeclined == some (⟨1⟩, ⟨1⟩, #[])
  -- Searching another player's library (e.g. Thada Adel) records `(searcher, libOwner)`
  -- on both finding and declining, and Opposition Agent does not override another player's library.
  let gOtherLib := addToLibraryTop g0 swordOfFireAndIce ⟨0⟩
  let swInP0Lib := (gOtherLib.objects.find? (fun o => o.name == "Sword of Fire and Ice" && o.zone == .library ⟨0⟩)).get!
  let gCrossStart := gOtherLib.beginLibrarySearchObj ⟨1⟩ (fun o => o.printed.isArtifact) "an artifact card"
    .hand (libraryOwner? := some ⟨0⟩)
  let crossSearcherKeepsChoice :=
    match gCrossStart.pending with
    | .resolutionChoice p _ => p == ⟨1⟩
    | _ => false
  let gCrossFound := Idle.settle (mustApply gCrossStart ⟨1⟩ (.choosePermanents #[swInP0Lib.id])) 40
  let gCrossDecline := Idle.settle (mustApply gCrossStart ⟨1⟩ .decline) 40
  let crossEventsOk :=
    lastSearch gCrossFound == some (⟨1⟩, ⟨0⟩, #[swInP0Lib.id]) &&
    lastSearch gCrossDecline == some (⟨1⟩, ⟨0⟩, #[])
  -- Direct 3-role separation (`chooser := ⟨0⟩`, `searcher? := some ⟨1⟩`, `libraryOwner? := some ⟨0⟩`)
  -- records `(⟨1⟩, ⟨0⟩)` on both non-empty and empty paths without conflating any role.
  let gRoleFound := gOtherLib.finishLibrarySearch ⟨0⟩ #[swInP0Lib.id] .hand none "an artifact card"
    (libraryOwner? := some ⟨0⟩) (searcher? := some ⟨1⟩)
  let gRoleDecline := gOtherLib.finishLibrarySearch ⟨0⟩ #[] .hand none "an artifact card"
    (libraryOwner? := some ⟨0⟩) (searcher? := some ⟨1⟩)
  let roleSepOk :=
    lastSearch gRoleFound == some (⟨1⟩, ⟨0⟩, #[swInP0Lib.id]) &&
    (gRoleFound.handObjects ⟨1⟩).any (·.name == "Sword of Fire and Ice") &&
    lastSearch gRoleDecline == some (⟨1⟩, ⟨0⟩, #[])
  agentControlsSearch && exiledNotInHand && agentCanCastExiled &&
    foundEventOk && declineEventOk && crossSearcherKeepsChoice && crossEventsOk && roleSepOk

/-! ## 3059–3060 — `Primal Vigor` (symmetric doubling for all players) -/

#guard (marRuling 3059).comment.contains "doesn't matter who controls the tokens or the creature"
#guard (marRuling 3060).comment.contains "enter the battlefield with"

/- Rulings 3059 & 3060:
1. While `⟨0⟩` controls `Primal Vigor`, opponent `⟨1⟩` creating 1 token creates 2 tokens,
   and putting 1 `+1/+1` counter on opponent's creature puts 2 `+1/+1` counters (3059).
2. Casting `Ravenous Tyrannosaurus` (Devour 3) and sacrificing 1 creature while `Primal
   Vigor` is on the battlefield enters with 6 `+1/+1` counters instead of 3 (3060). -/
#guard
  let g0 := addPermanent (addPermanent marMain3 primalVigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOpp := namedPermanent g0 "Grizzly Bears"
  let tokDef : CardDef := creature "Saproling" ManaCost.empty #[.saproling] 1 1
  let (g1, _) := g0.createToken ⟨1⟩ tokDef
  let g2 := g1.addCounters bearOpp .plusOnePlusOne 1
  let oppTokCount := ((g2.permanentsOf ⟨1⟩).filter (·.name == "Saproling")).size
  let oppCounters := (namedPermanent g2 "Grizzly Bears").status.counterCount .plusOnePlusOne
  let symmetricOppOk := oppTokCount == 2 && oppCounters == 2
  -- Devour 3 + Primal Vigor -> enters with 6 +1/+1 counters (3060)
  let gDev0 := addPermanent (addPermanent
    (withRedMana (withGreenMana (addToHand marMain3 ravenousTyrannosaurus ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2)
    primalVigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sacBear := namedPermanent gDev0 "Grizzly Bears"
  let trex := handCardNamed gDev0 ⟨0⟩ "Ravenous Tyrannosaurus"
  let gDev1 := passBoth (mustApply (mustApply gDev0 ⟨0⟩ (.cast trex.id)) ⟨0⟩ .pay)
  let gDev2 := mustApply gDev1 ⟨0⟩ (.choosePermanents #[sacBear.id])
  let gDev3 := match gDev2.pending with
    | .chooseReplacement p _ => mustApply gDev2 p .decline
    | _ => gDev2
  let gDevRes := Idle.settle gDev3 40
  let trexBf := namedPermanent gDevRes "Ravenous Tyrannosaurus"
  let etbDoubledOk :=
    !onBattlefield gDevRes "Grizzly Bears" &&
    trexBf.status.counterCount .plusOnePlusOne == 6
  symmetricOppOk && etbDoubledOk

/-! ## 3062–3064 — `Ravenous Tyrannosaurus` (Devour 3 & excess damage) -/

#guard (marRuling 3062).comment.contains "ignore whether the creature won't actually be destroyed"
#guard (marRuling 3063).comment.contains "deals damage to the target creature and its controller"

/- Rulings 3062 & 3063:
1. Casting `Ravenous Tyrannosaurus` and devouring 1 creature gives it 3 `+1/+1` counters (9/9).
2. Attacking with the 9/9 `Ravenous Tyrannosaurus` targeting opponent's 2/2 **indestructible**
   creature deals 2 damage to the indestructible creature (which survives!) and 7 excess
   damage to opponent `⟨1⟩`, ignoring indestructible (3062, 3063). -/
#guard
  let indes22 : CardDef :=
    { grizzlyBears with name := "Indestructible Bear", keywords := #[Keyword.indestructible] }
  let g0 := addPermanent (addPermanent
    (withRedMana (withGreenMana (addToHand marMain3 ravenousTyrannosaurus ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) indes22 ⟨1⟩ ⟨1⟩
  let sacBear := namedPermanent g0 "Grizzly Bears"
  let trexHand := handCardNamed g0 ⟨0⟩ "Ravenous Tyrannosaurus"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast trexHand.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[sacBear.id])
  let g2 := match g2.pending with
    | .chooseReplacement p _ => mustApply g2 p .decline
    | _ => g2
  let g3 := Idle.settle g2 40
  let trexBf := namedPermanent g3 "Ravenous Tyrannosaurus"
  let devour3Ok :=
    trexBf.status.counterCount .plusOnePlusOne == 3 &&
    g3.power trexBf == 9 && g3.toughness trexBf == 9
  -- Grant haste so it can attack this turn, target opponent's 2/2 indestructible creature
  let g4 := g3.createEffect (.keywordsUntilEot trexBf.id #[Keyword.haste])
  let g5 := passBoth (skipTo g4 .beginningOfCombat 40)
  let oppLifeBefore := (g5.player ⟨1⟩).life
  let indes := namedPermanent g5 "Indestructible Bear"
  let g6 := mustApply g5 ⟨0⟩ (.declareAttackers #[trexBf.id])
  let g7 := mustApply g6 ⟨0⟩ (.targets #[.permanent indes.id])
  let g8 := Idle.settle g7 40
  let indesAfter := namedPermanent g8 "Indestructible Bear"
  let excessDamageOk :=
    onBattlefield g8 "Indestructible Bear" &&
    indesAfter.status.damage == 2 &&
    (g8.player ⟨1⟩).life == oppLifeBefore - 7
  -- CR 113.2c / 702.82a–b: Multiple Devour instances work independently; sacrificing one
  -- creature for Devour 1 and one for Devour 2 yields 1 + 2 = 3 counters (not 6).
  let multiDevour : CardDef :=
    { (creature "Dual Devourer" (ManaCost.ofGeneric 2) #[.dinosaur] 2 2) with
      keywords := #[.counted .devour 1, .counted .devour 2] }
  let gMD0 := addPermanent (addPermanent (withGreenMana (addToHand marMain3 multiDevour ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩
  let bearMD := namedPermanent gMD0 "Grizzly Bears"
  let balothMD := namedPermanent gMD0 "Rumbling Baloth"
  let mdHand := handCardNamed gMD0 ⟨0⟩ "Dual Devourer"
  let gMD1 := passBoth (mustApply (mustApply gMD0 ⟨0⟩ (.cast mdHand.id)) ⟨0⟩ .pay)
  -- Instance 0 (Devour 1): sacrifice Grizzly Bears, then decline to finish instance 0 (+1 counter)
  let gMD2 := mustApply gMD1 ⟨0⟩ (.choosePermanents #[bearMD.id])
  let gMD3 := mustApply gMD2 ⟨0⟩ .decline
  -- Instance 1 (Devour 2): sacrifice Rumbling Baloth, then decline to finish instance 1 (+2 counters)
  let gMD4 := mustApply gMD3 ⟨0⟩ (.choosePermanents #[balothMD.id])
  let gMD5 := match gMD4.pending with
    | .chooseReplacement p _ => mustApply gMD4 p .decline
    | _ => gMD4
  let gMDRes := Idle.settle gMD5 40
  let mdBf := namedPermanent gMDRes "Dual Devourer"
  let multiDevourOk :=
    !onBattlefield gMDRes "Grizzly Bears" &&
    !onBattlefield gMDRes "Rumbling Baloth" &&
    mdBf.status.counterCount .plusOnePlusOne == 3
  devour3Ok && excessDamageOk && multiDevourOk

/-! ## 3068–3069 — `Reanimate` (graveyard card MV, not Clone copy MV) -/

#guard (marRuling 3068).comment.contains "mana value of the card in your graveyard"
#guard (marRuling 3069).comment.contains "after the creature is already on the battlefield"

/- Ruling 3068:
Reanimating `Clever Impersonator` (MV 4 in graveyard) and choosing to have it enter as a
copy of `Ravenous Tyrannosaurus` (MV 6 on battlefield) causes you to lose 4 life (its
graveyard card MV), NOT 6 life. -/
#guard
  let g0 := addPermanent (addToGraveyard
    (withBlackMana (addToHand marMain3 reanimate ⟨0⟩) ⟨0⟩ 2)
    cleverImpersonator ⟨0⟩) ravenousTyrannosaurus ⟨1⟩ ⟨1⟩
  let ciGy := namedGraveyardCard g0 ⟨0⟩ "Clever Impersonator"
  let trex := namedPermanent g0 "Ravenous Tyrannosaurus"
  let rean := handCardNamed g0 ⟨0⟩ "Reanimate"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ rean.id (.card ciGy.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .chooseReplacement p _ => mustApply g1 p (.choosePermanents #[trex.id])
    | _ => g1
  let gRes := Idle.settle g2 40
  (gRes.player ⟨0⟩).life == life0 - 4 &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Ravenous Tyrannosaurus")).size == 1

/-! ## 3085 — `Savage Beating` (Entwine & combat-only timing) -/

#guard (marRuling 3085).comment.contains "There isn't a main phase between the two combat phases"

/- Ruling 3085:
1. `Savage Beating` cannot be cast during a main phase ("Cast this spell only during combat on your turn").
2. Cast during combat with Entwine paid (`{3}{R}{R}` + `{1}{R}` = 7 mana): chooses BOTH modes —
   creatures gain double strike, untap, and an extra combat phase begins directly after the
   current combat phase without a main phase in between. -/
#guard
  let g0 := addPermanent (withRedMana (addToHand marMain3 savageBeating ⟨0⟩) ⟨0⟩ 7)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let sbMain := handCardNamed g0 ⟨0⟩ "Savage Beating"
  let blockedInMain := !(g0.apply ⟨0⟩ (.cast sbMain.id)).isOk
  -- Enter combat, declare Grizzly Bears as attacker (tapping it), then cast entwined Savage Beating
  let gComb := passBoth (skipTo g0 .beginningOfCombat 40)
  let bear := namedPermanent gComb "Grizzly Bears"
  let gAtk := withRedMana (mustApply gComb ⟨0⟩ (.declareAttackers #[bear.id])) ⟨0⟩ 7
  let sbComb := handCardNamed gAtk ⟨0⟩ "Savage Beating"
  let g1 := mustApply gAtk ⟨0⟩ (.cast sbComb.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- pay Entwine!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let bearAfter := namedPermanent g3 "Grizzly Bears"
  -- Advance past blockers, combat damage, and end of combat: next step must be beginningOfCombat (3085)!
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨1⟩ (.declareBlockers #[])
  let g6 := skipTo g5 .endOfCombat 40
  let gAfterEoc := passBoth g6
  let entwineBothModesOk :=
    (g3.currentKeywords bearAfter).any (· == Keyword.doubleStrike) &&
    !bearAfter.status.tapped &&
    (g3.player ⟨0⟩).manaPool.total == 0 &&
    gAfterEoc.step == .beginningOfCombat
  blockedInMain && entwineBothModesOk

/-! ## 3091, 3093 — `Saw in Half` (LKI rounded-up P/T & no tokens on indestructible / RIP) -/

#guard (marRuling 3091).comment.contains "indestructible"
#guard (marRuling 3093).comment.contains "last on the battlefield to determine the power and toughness"

/- Rulings 3091 & 3093:
1. Casting `Saw in Half` on `Arasta of the Endless Web` (3/5) destroys it and creates TWO
   token copies with base P/T 2/3 (half of 3 and 5 rounded up, 3093).
2. Casting `Saw in Half` on an indestructible creature or while `Rest in Peace` is on the
   battlefield creates ZERO tokens (3091). -/
#guard
  -- 1. 3/5 Arasta -> two 2/3 copies (3093; note legend rule keeps 1 after SBA, so check pumped nonlegendary 3/5)
  let spider35 : CardDef := creature "Giant Spider Test" (ManaCost.ofGenericAndColor 2 .green) #[.spider] 3 5
  let g0 := addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    spider35 ⟨0⟩ ⟨0⟩
  let sp := namedPermanent g0 "Giant Spider Test"
  let sih := handCardNamed g0 ⟨0⟩ "Saw in Half"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sih.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let copies := (g1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "Giant Spider Test")
  let lkiHalfOk :=
    copies.size == 2 &&
    copies.all (fun t => g1.power t == 2 && g1.toughness t == 3)
  -- 2. Rest in Peace exiles instead of dying -> 0 tokens created (3091)
  let gRip0 := addPermanent (addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    restInPeace ⟨0⟩ ⟨0⟩) spider35 ⟨0⟩ ⟨0⟩
  let spR := namedPermanent gRip0 "Giant Spider Test"
  let sihR := handCardNamed gRip0 ⟨0⟩ "Saw in Half"
  let gRip1 := Idle.settle (mustApply (proposeTargeted gRip0 ⟨0⟩ sihR.id (.permanent spR.id)) ⟨0⟩ .pay) 40
  let ripZeroTokens := ((gRip1.permanentsOf ⟨0⟩).filter (·.printed.isToken)).isEmpty
  -- 3. Indestructible creature survives -> 0 tokens created (3091)
  let indes35 : CardDef := { spider35 with keywords := #[Keyword.indestructible] }
  let gInd0 := addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    indes35 ⟨0⟩ ⟨0⟩
  let spI := namedPermanent gInd0 "Giant Spider Test"
  let sihI := handCardNamed gInd0 ⟨0⟩ "Saw in Half"
  let gInd1 := Idle.settle (mustApply (proposeTargeted gInd0 ⟨0⟩ sihI.id (.permanent spI.id)) ⟨0⟩ .pay) 40
  let indesZeroTokens :=
    onBattlefield gInd1 "Giant Spider Test" &&
    ((gInd1.permanentsOf ⟨0⟩).filter (·.printed.isToken)).isEmpty
  lkiHalfOk && ripZeroTokens && indesZeroTokens

/-! ## 3096–3097, 3099–3100, 3102 — `Skithiryx, the Blight Dragon` (Infect & Regenerate) -/

#guard (marRuling 3096).comment.contains "ten or more poison counters loses the game"
#guard (marRuling 3097).comment.contains "regeneration ability creates a replacement effect"
#guard (marRuling 3099).comment.contains "-1/-1 counters being put on that creature or that many poison counters"
#guard (marRuling 3100).comment.contains "all damage marked on Skithiryx is healed, it becomes tapped"

/- Rulings 3096, 3097, 3099, & 3100:
1. Unblocked `Skithiryx` (4/4 Infect) deals 4 poison counters to opponent `⟨1⟩` without
   changing `⟨1⟩`'s life total (3099).
2. Blocking `Skithiryx` with a 5/5 creature puts 4 `-1 / -1` counters on the blocker (making
   it 1/1), NOT marked damage (3099).
3. Reaching 10 poison counters loses the game via SBA (3096).
4. Activating `{B}{B}: Regenerate Skithiryx` prevents `Infernal Grasp` from destroying
   Skithiryx, tapping it instead (3097, 3100). -/
#guard
  -- 1. Unblocked infect -> 4 poison counters, 0 life lost (3099)
  let g0 := addPermanent marMain3 skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Skithiryx, the Blight Dragon"]) 40
  let infectPlayerOk :=
    (gHit.player ⟨1⟩).life == oppLife0 &&
    (gHit.player ⟨1⟩).poison == 4
  -- 2. Blocked by a 5/5 -> 4 -1/-1 counters on blocker (3099)
  let bigFlyer : CardDef :=
    { (creature "Big Angel" (ManaCost.ofGeneric 5) #[.angel] 5 5) with keywords := #[Keyword.flying] }
  let gBlk0 := addPermanent (addPermanent marMain3 skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩)
    bigFlyer ⟨1⟩ ⟨1⟩
  let gBlk := Idle.settle (attackWith gBlk0 #["Skithiryx, the Blight Dragon"]
    #[("Big Angel", "Skithiryx, the Blight Dragon")]) 40
  let angel := namedPermanent gBlk "Big Angel"
  let infectCreatureOk :=
    angel.status.counterCount .minusOneMinusOne == 4 &&
    angel.status.damage == 0 &&
    gBlk.power angel == 1 && gBlk.toughness angel == 1
  -- 3. 10 poison counters SBA loss (3096)
  let gPois := (gHit.record (GameEvent.poisoned gHit.turnNumber ⟨1⟩ 6 (cause := .oneShotEffect none none none))).checkSBA
  let tenPoisonLoses := gPois.over && (gPois.player ⟨1⟩).lost
  -- 4. Regenerate saves Skithiryx from Infernal Grasp and taps it (3097, 3100)
  let gReg0 := addPermanent (withBlackMana (addToHand marMain3 infernalGrasp ⟨0⟩) ⟨0⟩ 4)
    skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩
  let skith := namedPermanent gReg0 "Skithiryx, the Blight Dragon"
  let gReg1 := Idle.settle (mustApply (mustApply gReg0 ⟨0⟩ (.activate skith.id 1)) ⟨0⟩ .pay) 40
  let grasp := handCardNamed gReg1 ⟨0⟩ "Infernal Grasp"
  let gReg2 := Idle.settle (mustApply (proposeTargeted gReg1 ⟨0⟩ grasp.id (.permanent skith.id)) ⟨0⟩ .pay) 40
  let skithAfter := namedPermanent gReg2 "Skithiryx, the Blight Dragon"
  let regenOk :=
    onBattlefield gReg2 "Skithiryx, the Blight Dragon" &&
    skithAfter.status.tapped &&
    skithAfter.status.regenerationShields == 0
  infectPlayerOk && infectCreatureOk && tenPoisonLoses && regenOk

/-! ## 3108, 3111 — `Sundering Growth` (Populate) -/

#guard (marRuling 3108).comment.contains "Populate doesn't target the creature token"
#guard (marRuling 3111).comment.contains "You won't populate"

/- Rulings 3108 & 3111:
1. Casting `Sundering Growth` targeting opponent's `Horn of Greed` destroys it and
   populates your 3/3 Beast creature token (creating a second 3/3 Beast token, 3108).
2. If the target artifact is destroyed in response, `Sundering Growth` fizzles and you do
   NOT populate (3111). -/
#guard
  let beastDef : CardDef := creature "Beast" ManaCost.empty #[.beast] 3 3
  let g0 := addPermanent (withGreenMana (addToHand marMain3 sunderingGrowth ⟨0⟩) ⟨0⟩ 2)
    hornOfGreed ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.createToken ⟨0⟩ beastDef
  let horn := namedPermanent g0 "Horn of Greed"
  let sg := handCardNamed g0 ⟨0⟩ "Sundering Growth"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sg.id (.permanent horn.id)) ⟨0⟩ .pay) 40
  let populateOk :=
    !onBattlefield g1 "Horn of Greed" &&
    ((g1.permanentsOf ⟨0⟩).filter (·.name == "Beast")).size == 2
  -- Fizzle -> no populate (3111)
  let gF0 := addPermanent (withGreenMana (addToHand (addToHand marMain3 sunderingGrowth ⟨0⟩)
    sunderingGrowth ⟨0⟩) ⟨0⟩ 4) hornOfGreed ⟨1⟩ ⟨1⟩
  let (gF0, _) := gF0.createToken ⟨0⟩ beastDef
  let hornF := namedPermanent gF0 "Horn of Greed"
  let sg1 := (gF0.handObjects ⟨0⟩)[0]!
  let sg2 := (gF0.handObjects ⟨0⟩)[1]!
  let gF1 := mustApply (proposeTargeted gF0 ⟨0⟩ sg1.id (.permanent hornF.id)) ⟨0⟩ .pay
  let gF2 := mustApply (proposeTargeted gF1 ⟨0⟩ sg2.id (.permanent hornF.id)) ⟨0⟩ .pay
  let gFRes := Idle.settle gF2 40
  -- First resolving Sundering Growth destroys Horn + populates (2 Beasts); second fizzles (still 2, not 3!)
  let fizzleNoPopOk := ((gFRes.permanentsOf ⟨0⟩).filter (·.name == "Beast")).size == 2
  populateOk && fizzleNoPopOk

/-! ## 3134–3135 — `Unnatural Growth` (stacking P/T doubling) -/

#guard (marRuling 3134).comment.contains "becomes a 4/4 creature when the first ability resolves and then becomes an 8/8"

/- Ruling 3134:
Controlling two copies of `Unnatural Growth` doubles `Grizzly Bears` (2/2) to 4/4 on the
first beginning-of-combat trigger and to 8/8 on the second! -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent marMain3 unnaturalGrowth ⟨0⟩ ⟨0⟩)
    unnaturalGrowth ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gComb := Idle.settle (skipTo g0 .beginningOfCombat 40) 40
  let bear := namedPermanent gComb "Grizzly Bears"
  gComb.power bear == 8 && gComb.toughness bear == 8

/-! ## 3137 — `Winds of Change` -/

#guard (marRuling 3137).comment.contains "equal to the number of cards they shuffled into their own library"

/- Ruling 3137:
Each player shuffles their hand into their library and draws that many cards: `⟨0⟩` had
2 other cards in hand (draws 2) and `⟨1⟩` had 3 cards in hand (draws 3). -/
#guard
  let g0 := emptyHand (withRedMana marMain3 ⟨0⟩ 2) ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 windsOfChange ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 island ⟨1⟩) plains ⟨1⟩) swamp ⟨1⟩
  let woc := handCardNamed g0 ⟨0⟩ "Winds of Change"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast woc.id)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).hand.size == 2 && (gRes.player ⟨1⟩).hand.size == 3

/-! ## 3138–3139 — `Wolverine, Best There Is` -/

#guard (marRuling 3139).comment.contains "divided or assigned before doubling"

/- Rulings 3138 & 3139:
1. Unblocked 2/2 `Wolverine, Best There Is` deals 4 combat damage (doubled!).
2. Blocked by a 2/2 `Grizzly Bears` after activating `{1}{G}: Regenerate Wolverine`:
   Wolverine deals 4 combat damage to the Bear (destroying it), Wolverine regenerates and
   survives, and at the beginning of the end step gets a `+1/+1` counter (3/3)! -/
#guard
  -- 1. Unblocked Wolverine deals 4 damage
  let g0 := addPermanent marMain3 wolverineBestThereIs ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Wolverine, Best There Is"]) 40
  let doubleDamageOk := (gHit.player ⟨1⟩).life == oppLife0 - 4
  -- 2. Blocked by Bear + Regenerate -> survives & gets +1/+1 counter at end step
  let gB0 := addPermanent (addPermanent (withGreenMana marMain3 ⟨0⟩ 2)
    wolverineBestThereIs ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let wolv := namedPermanent gB0 "Wolverine, Best There Is"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.activate wolv.id 0)) ⟨0⟩ .pay) 40
  let gB2 := Idle.settle (attackWith gB1 #["Wolverine, Best There Is"]
    #[("Grizzly Bears", "Wolverine, Best There Is")]) 40
  let gEnd := Idle.settle (skipTo gB2 .end 60) 40
  let wolvEnd := namedPermanent gEnd "Wolverine, Best There Is"
  let regenAndCounterOk :=
    !onBattlefield gEnd "Grizzly Bears" &&
    onBattlefield gEnd "Wolverine, Best There Is" &&
    wolvEnd.status.counterCount .plusOnePlusOne == 1 &&
    gEnd.power wolvEnd == 3 && gEnd.toughness wolvEnd == 3
  doubleDamageOk && regenAndCounterOk

end Mtg.Engine.MarRulingTests.Part3
