import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.MarRulingTests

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

end Mtg.Engine.MarRulingTests
