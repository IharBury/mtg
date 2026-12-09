import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Teenage Mutant Ninja Turtles (TMT) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature TMT cards and engine
extensions:
- `Karai, Future of the Foot`: `CastContextPred.sneakPaid` (`thisTurn := true`)
  returns creature from graveyard to battlefield on the sneak turn, and to hand
  on subsequent turns.
- `Raph & Leo, Sibling Rivals`: `Condition.isFirstCombatPhaseOfTurn` untaps
  attackers and grants an additional combat phase on the first combat of the
  turn, but does not trigger again during the extra combat phase.
- `Turtle Van`: `CostKind.crew` + `ObjectHistoryPred.crewedThisTurn` tracks
  which creatures crewed the Vehicle this turn, puts a `+1/+1` counter on one,
  and doubles `+1/+1` counters only on Mutants, Ninjas, or Turtles.
- `Rat King, Verminister`: Disappear Rat token + `+1/+1` counter, and
  sacrificing three Rats to return target creature card and all other cards
  with the same name from your graveyard to the battlefield tapped.
- `Broadcast Takeover`: gains control of all opponent artifacts until end of
  turn, untaps them, and grants haste.
- `Raphael, Ninja Destroyer` + `Agent.choose`: `StaticCombatRule.mustBeBlockedIfAble`
  (CR 509.1c) enforcement and AI blocker selection.
- `Wingnut, Bat on the Belfry`: Alliance choice of flying/menace/haste until
  end of turn and attack pump to other attacking creatures.
- `Mikey & Leo, Chaos & Order`: once-each-turn draw on putting a counter.
- `Dark Leo & Shredder`: attacking Ninjas have deathtouch; combat damage
  creates a Ninja token and halves opponent's life (rounded up) at 5+ Ninjas.
- `Renet, Temporal Apprentice`: bounces only other nonland permanents that
  entered this turn.
- `Stomped by the Foot` (sacrifice kicker) and `Saved by the Shell` (Turtle
  cost reduction).
- `Northampton Farm`: exiling owned creatures and returning one to battlefield
  and the rest to hand.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtles

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerPrecombatMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ### `Karai, Future of the Foot` (sneakPaid thisTurn -> battlefield vs. later turn -> hand) -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addPermanent
    (addToHand tmtCardMain karaiFutureOfTheFoot ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) crawWurm ⟨0⟩
  -- Turn 1 combat: attack unblocked with Bears, cast Karai via Sneak {2}{W}{B}!
  let gC := passBoth (skipTo g0 .beginningOfCombat 80)
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[(namedPermanent gC "Grizzly Bears").id])
  let gDB := everyColor (mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let karai := handCardNamed gDB ⟨0⟩ "Karai, Future of the Foot"
  let bears := namedPermanent gDB "Grizzly Bears"
  let gSnk := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak karai.id bears.id)) ⟨0⟩ .pay) 40
  -- Advance past combat damage: Karai's trigger targets Hill Giant -> returns to BATTLEFIELD because sneak paid THIS turn!
  let gDmg := passBoth gSnk
  let hgGy := namedGraveyardCard gDmg ⟨0⟩ "Hill Giant"
  let gTgt1 := match gDmg.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDmg ⟨0⟩ (.target (.card hgGy.id))) 40
    | _ => Idle.settle gDmg 40
  let sneakTurnReturnedToBf := onBattlefield gTgt1 "Hill Giant"
  -- Advance to player 0's NEXT turn and attack unblocked with Karai:
  -- sneak cost was NOT paid THIS turn -> returns Craw Wurm to HAND instead!
  let gNext := advanceToPlayerPrecombatMain gTgt1 ⟨0⟩
  let gC2 := passBoth (skipTo gNext .beginningOfCombat 80)
  let gAtt2 := mustApply gC2 ⟨0⟩ (.declareAttackers #[(namedPermanent gC2 "Karai, Future of the Foot").id])
  let gDB2 := mustApply (skipToPending gAtt2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDmg2 := passBoth gDB2
  let cwGy := namedGraveyardCard gDmg2 ⟨0⟩ "Craw Wurm"
  let gTgt2 := match gDmg2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDmg2 ⟨0⟩ (.target (.card cwGy.id))) 40
    | _ => Idle.settle gDmg2 40
  let laterTurnReturnedToHand := inHand gTgt2 ⟨0⟩ "Craw Wurm" && !onBattlefield gTgt2 "Craw Wurm"
  sneakTurnReturnedToBf && laterTurnReturnedToHand

/-! ### `Raph & Leo, Sibling Rivals` (extra combat ONLY on first combat phase of turn) -/

#guard
  let g0 := addPermanent tmtCardMain raphAndLeoSiblingRivals ⟨0⟩ ⟨0⟩
  let gC1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let rl := namedPermanent gC1 "Raph & Leo, Sibling Rivals"
  let gAtt1 := mustApply gC1 ⟨0⟩ (.declareAttackers #[rl.id])
  let gTgt1 := match gAtt1.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gAtt1 ⟨0⟩ (.target (.permanent rl.id))) 40
    | _ => Idle.settle gAtt1 40
  let extraScheduled1 := gTgt1.additionalCombatPhases == 1 && !(namedPermanent gTgt1 "Raph & Leo, Sibling Rivals").status.tapped
  let gDB1 := mustApply (skipToPending gTgt1 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Second combat phase: attack again -> isFirstCombatPhaseOfTurn is FALSE, so NO third combat phase!
  let gC2 := passBoth (skipTo gDB1 .beginningOfCombat 80)
  let gAtt2 := Idle.settle (mustApply gC2 ⟨0⟩ (.declareAttackers #[rl.id])) 40
  let noThirdCombat := gAtt2.additionalCombatPhases == 0
  let gDB2 := mustApply (skipToPending gAtt2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB2 .postcombatMain 80) 40
  -- Dealt 2 damage in combat 1 + 2 damage in combat 2 = 4 total (opp life 20 -> 16)
  extraScheduled1 && noThirdCombat && life gPost ⟨1⟩ == 16

/-! ### `Turtle Van` (Crew 1 + crewedThisTurn + Mutant/Ninja/Turtle counter doubling) -/

#guard
  -- Case 1: Leonardo, Cutting Edge (Turtle, already has 1 +1/+1 counter) crews Turtle Van ->
  -- Turtle Van attacks -> puts +1/+1 counter (2) -> doubles because Turtle (4)!
  let g0 := addPermanent (addPermanent tmtCardMain turtleVan ⟨0⟩ ⟨0⟩) leonardoCuttingEdge ⟨0⟩ ⟨0⟩
  let leo := namedPermanent g0 "Leonardo, Cutting Edge"
  let g1 := g0.recordPutCounters leo.id .plusOnePlusOne 1
  let van := namedPermanent g1 "Turtle Van"
  let gCrew := mustApply (mustApply g1 ⟨0⟩ (.activate van.id 0)) ⟨0⟩ (.choosePermanents #[leo.id])
  let gCrewed := Idle.settle gCrew 40
  let gAtt := passBoth (skipTo gCrewed .beginningOfCombat 80)
  let gDecl := mustApply gAtt ⟨0⟩ (.declareAttackers #[van.id])
  let gRes := match gDecl.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDecl ⟨0⟩ (.target (.permanent leo.id))) 40
    | _ => Idle.settle gDecl 40
  let turtleDoubled := counters gRes "Leonardo, Cutting Edge" == 4
  -- Case 2: Grizzly Bears (not Mutant/Ninja/Turtle) crews Turtle Van -> puts 1 counter, NO doubling (1)!
  let gB0 := addPermanent (addPermanent tmtCardMain turtleVan ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent gB0 "Grizzly Bears"
  let vanB := namedPermanent gB0 "Turtle Van"
  let gBCrewed := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.activate vanB.id 0)) ⟨0⟩ (.choosePermanents #[bears.id])) 40
  let gBAtt := passBoth (skipTo gBCrewed .beginningOfCombat 80)
  let gBDecl := mustApply gBAtt ⟨0⟩ (.declareAttackers #[vanB.id])
  let gBRes := match gBDecl.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gBDecl ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle gBDecl 40
  let bearNotDoubled := counters gBRes "Grizzly Bears" == 1
  turtleDoubled && bearNotDoubled

/-! ### `Rat King, Verminister` (sacrifice 3 Rats -> return target creature + all same-name cards tapped) -/

#guard
  let ratToken : CardDef := fromOracle ["Rat", "", "Creature — Rat", "1/1"]
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent (addPermanent (addPermanent
    tmtCardMain ratKingVerminister ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let rk := namedPermanent g0 "Rat King, Verminister"
  let bear1 := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let rats := (g0.permanentsOf ⟨0⟩).filter (·.name == "Rat")
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate rk.id 0)) ⟨0⟩ (.target (.card bear1.id))
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (rats.map (·.id)))
  let g3 := Idle.settle g2 40
  let bearsOnBf := g3.battlefield.filter (·.name == "Grizzly Bears")
  bearsOnBf.size == 2 && bearsOnBf.all (·.status.tapped) && (g3.permanentsOf ⟨0⟩ |>.filter (·.name == "Rat")).isEmpty

/-! ### `Broadcast Takeover` (gain control of all opponent artifacts until EOT, untap, haste) -/

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtCardMain broadcastTakeover ⟨0⟩) ⟨0⟩ 6)
    omniCheesePizza ⟨1⟩ ⟨1⟩) buzzBots ⟨1⟩ ⟨1⟩
  let g1 := tapped (tapped g0 "Omni-Cheese Pizza") "Buzz Bots"
  let bt := handCardNamed g1 ⟨0⟩ "Broadcast Takeover"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bt.id)) ⟨0⟩ .pay) 40
  let pizza := namedPermanent g2 "Omni-Cheese Pizza"
  let bots := namedPermanent g2 "Buzz Bots"
  g2.controllerOf pizza == some ⟨0⟩ && !pizza.status.tapped &&
    g2.controllerOf bots == some ⟨0⟩ && !bots.status.tapped && g2.hasHaste bots

/-! ### `Raphael, Ninja Destroyer` + `Agent.choose` (`mustBeBlockedIfAble` CR 509.1c) -/

#guard
  -- Case 1: Untapped able blocker -> Agent.choose chooses to block Raphael legally!
  let g0 := addPermanent (addPermanent tmtCardMain raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let raph := namedPermanent g1 "Raphael, Ninja Destroyer"
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers #[raph.id])) .declareBlockers 80
  let (aiLegal, aiBlocksRaph) :=
    match Agent.choose g2 ⟨1⟩ with
    | none => (false, false)
    | some aiAct =>
      match g2.apply ⟨1⟩ aiAct with
      | .ok g3 => (true, !(g3.blockersOf raph.id).isEmpty)
      | .error _ => (false, false)
  -- Case 2: Blocker is tapped -> unable to block, so declaring no blockers is legal!
  let gT0 := tapped (addPermanent (addPermanent tmtCardMain raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) "Grizzly Bears"
  let gT1 := passBoth (skipTo gT0 .beginningOfCombat 80)
  let raphT := namedPermanent gT1 "Raphael, Ninja Destroyer"
  let gT2 := skipToPending (mustApply gT1 ⟨0⟩ (.declareAttackers #[raphT.id])) .declareBlockers 80
  let tappedNoBlockOk := (gT2.apply ⟨1⟩ (.declareBlockers #[])).isOk
  aiLegal && aiBlocksRaph && tappedNoBlockOk

/-! ### `Wingnut, Bat on the Belfry` (Alliance keyword choice + attack pump to other attackers) -/

#guard
  let g0 := addPermanent (everyColor (addToHand tmtCardMain squirrelanoids ⟨0⟩) ⟨0⟩ 4)
    wingnutBatOnTheBelfry ⟨0⟩ ⟨0⟩
  let sq := handCardNamed g0 ⟨0⟩ "Squirrelanoids"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay))
  -- Choose mode 0 (flying) from Wingnut's Alliance choice
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  let wn := namedPermanent g2 "Wingnut, Bat on the Belfry"
  let sqBf := namedPermanent g2 "Squirrelanoids"
  let hasFly := g2.hasKeyword wn (· == Keyword.flying)
  -- Give Squirrelanoids haste so both attack; Wingnut's attack trigger pumps Squirrelanoids (+1/+0 -> 2/1)!
  let g3 := g2.createEffect (.keywordsUntilEot sqBf.id #[Keyword.haste])
  let gC := passBoth (skipTo g3 .beginningOfCombat 80)
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[wn.id, sqBf.id])) 40
  hasFly && gAtt.power (namedPermanent gAtt "Squirrelanoids") == 2 &&
    gAtt.power (namedPermanent gAtt "Wingnut, Bat on the Belfry") == 1

/-! ### `Mikey & Leo, Chaos & Order` (once-each-turn counter draw) -/

#guard
  let putCounter : CardDef := fromOracle ["Test Counter Spell", "{G}", "Instant",
    "Put a +1/+1 counter on target creature."]
  let g0 := addPermanent (withGreenMana (addToHand (addToHand tmtCardMain putCounter ⟨0⟩) putCounter ⟨0⟩) ⟨0⟩ 4)
    mikeyAndLeoChaosAndOrder ⟨0⟩ ⟨0⟩
  let ml := namedPermanent g0 "Mikey & Leo, Chaos & Order"
  let c1 := handCardNamed g0 ⟨0⟩ "Test Counter Spell"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ c1.id (.permanent ml.id)) ⟨0⟩ .pay) 40
  let handAfterFirst := handSize g1 ⟨0⟩  -- 1 spell left + 1 drawn = 2
  let c2 := handCardNamed g1 ⟨0⟩ "Test Counter Spell"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ c2.id (.permanent ml.id)) ⟨0⟩ .pay) 40
  let handAfterSecond := handSize g2 ⟨0⟩  -- 0 spells left + 0 drawn = 1 (did NOT trigger a second time!)
  handAfterFirst == 2 && handAfterSecond == 1 && counters g2 "Mikey & Leo, Chaos & Order" == 2

/-! ### `Dark Leo & Shredder` (attacking Ninjas deathtouch + 5+ Ninjas half-life loss) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    tmtCardMain darkLeoAndShredder ⟨0⟩ ⟨0⟩)
    leonardoCuttingEdge ⟨0⟩ ⟨0⟩) donatelloGadgetMaster ⟨0⟩ ⟨0⟩) shredderUnrelenting ⟨0⟩ ⟨0⟩
  -- 4 Ninjas on battlefield; Dark Leo & Shredder (1/3) attacks -> has deathtouch, deals 1 damage (20 -> 19),
  -- creates 5th Ninja token -> 5 Ninjas controlled -> opponent loses half of 19 rounded up (10) -> life = 9!
  let gC := passBoth (skipTo g0 .beginningOfCombat 80)
  let dls := namedPermanent gC "Dark Leo & Shredder"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[dls.id])
  let hasDtAttacking := gAtt.hasKeyword (namedPermanent gAtt "Dark Leo & Shredder") (· == Keyword.deathtouch)
  let gDB := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB .postcombatMain 80) 40
  hasDtAttacking && onBattlefield gPost "Ninja" && life gPost ⟨1⟩ == 9

/-! ### `Renet, Temporal Apprentice` (bounces only other nonland permanents that entered this turn) -/

#guard
  -- Pre-existing permanent (`Hill Giant` from start) + permanent cast THIS turn (`Grizzly Bears`) + land played THIS turn (`Forest`)
  let g0 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtCardMain
    grizzlyBears ⟨0⟩) forest ⟨0⟩) renetTemporalApprentice ⟨0⟩) ⟨0⟩ 10) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ (.playLand (handCardNamed g0 ⟨0⟩ "Forest").id)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Grizzly Bears").id)) ⟨0⟩ .pay) 40
  -- Advance to next turn? No, Hill Giant was added via addPermanent without an enters event this turn!
  -- Cast Renet -> bounces Grizzly Bears (entered this turn), keeps Hill Giant (didn't enter this turn), Forest (land), and Renet (other)!
  let renet := handCardNamed g2 ⟨0⟩ "Renet, Temporal Apprentice"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast renet.id)) ⟨0⟩ .pay) 40
  onBattlefield g3 "Renet, Temporal Apprentice" &&
    onBattlefield g3 "Hill Giant" &&
    onBattlefield g3 "Forest" &&
    !onBattlefield g3 "Grizzly Bears" && inHand g3 ⟨0⟩ "Grizzly Bears"

/-! ### `Stomped by the Foot` (sacrifice kicker) & `Saved by the Shell` (Turtle cost reduction) -/

#guard
  -- Stomped by the Foot kicked (sacrificing Skateboard) kills a 5/5 (`Foot Ninjas`)!
  let g0 := addPermanent (addPermanent (withBlackMana (addToHand tmtCardMain stompedByTheFoot ⟨0⟩) ⟨0⟩ 4)
    skateboard ⟨0⟩ ⟨0⟩) footNinjas ⟨1⟩ ⟨1⟩
  let sbf := handCardNamed g0 ⟨0⟩ "Stomped by the Foot"
  let fn := namedPermanent g0 "Foot Ninjas"
  let sb := namedPermanent g0 "Skateboard"
  let g1 := mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sbf.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.permanent fn.id))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[sb.id])
  let g2 := Idle.settle g1 40
  let kickedKilled := !onBattlefield g2 "Foot Ninjas" && !onBattlefield g2 "Skateboard"
  -- Saved by the Shell ({1}{G}) cast for just {G} when controlling a Turtle (`Leonardo, Cutting Edge`)!
  let gS0 := addPermanent (withGreenMana (addToHand tmtCardMain savedByTheShell ⟨0⟩) ⟨0⟩ 1)
    leonardoCuttingEdge ⟨0⟩ ⟨0⟩
  let sbs := handCardNamed gS0 ⟨0⟩ "Saved by the Shell"
  let leo := namedPermanent gS0 "Leonardo, Cutting Edge"
  let gS1 := Idle.settle (mustApply (proposeTargeted gS0 ⟨0⟩ sbs.id (.permanent leo.id)) ⟨0⟩ .pay) 40
  let leoAfter := namedPermanent gS1 "Leonardo, Cutting Edge"
  let shellOk := counters gS1 "Leonardo, Cutting Edge" == 1 &&
    gS1.hasKeyword leoAfter (· == Keyword.trample) &&
    gS1.hasKeyword leoAfter (· == Keyword.indestructible)
  kickedKilled && shellOk

/-! ### `Northampton Farm` (exile owned creatures; sacrifice returns 1 to battlefield & others to hand) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor tmtCardMain ⟨0⟩ 8)
    northamptonFarm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let farm := namedPermanent g0 "Northampton Farm"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Exile Bears (ability 1), untap Farm, exile Giant (ability 1), untap Farm, sacrifice Farm (ability 2)!
  let g1 := Idle.settle (activateId g0 farm.id 1 [.target (.permanent bears.id)]) 40
  let g2 := setTapped g1 farm.id false
  let g3 := Idle.settle (activateId g2 farm.id 1 [.target (.permanent giant.id)]) 40
  let g4 := setTapped g3 farm.id false
  let g5 := passBoth (activateId g4 farm.id 2)
  let bearEx := (g5.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[bearEx.id])) 40
  !onBattlefield g6 "Northampton Farm" &&
    onBattlefield g6 "Grizzly Bears" &&
    inHand g6 ⟨0⟩ "Hill Giant"

/-! ### PR Review Regression: CR 509.1c optimal bipartite reassignment (flying/reach + menace) -/

#guard
  -- Scenario 1 (flying + reach bipartite reassignment):
  -- Attacker A (flying, must be blocked), Attacker B (ground, must be blocked);
  -- Blocker X (reach, can block A or B), Blocker Y (ground, can block only B).
  -- Declaring X blocks B (obeying 1 of 2) MUST be rejected; X blocks A + Y blocks B MUST succeed;
  -- Agent.choose MUST pick an optimal declaration obeying both requirements!
  let attA : CardDef := fromOracle ["Must A", "{2}{R}", "Creature — Mutant", "2/2",
    "Flying", "Must A must be blocked if able."]
  let attB : CardDef := fromOracle ["Must B", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B must be blocked if able."]
  let blkX : CardDef := fromOracle ["Reach X", "{1}{G}", "Creature — Spider", "2/4", "Reach"]
  let blkY : CardDef := fromOracle ["Ground Y", "{1}{G}", "Creature — Bear", "2/2"]
  -- Insert B before A on battlefield so a naive battlefield-order greedy loop would pair X -> B first!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent tmtCardMain
    attB ⟨0⟩ ⟨0⟩) attA ⟨0⟩ ⟨0⟩) blkX ⟨1⟩ ⟨1⟩) blkY ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let a := namedPermanent g1 "Must A"
  let b := namedPermanent g1 "Must B"
  let x := namedPermanent g1 "Reach X"
  let y := namedPermanent g1 "Ground Y"
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers #[b.id, a.id])) .declareBlockers 80
  let suboptimalRejected := !(g2.apply ⟨1⟩ (.declareBlockers #[(x.id, b.id)])).isOk
  let optimalAccepted := (g2.apply ⟨1⟩ (.declareBlockers #[(x.id, a.id), (y.id, b.id)])).isOk
  let aiObeysBoth := match Agent.choose g2 ⟨1⟩ with
    | none => false
    | some act =>
      match g2.apply ⟨1⟩ act with
      | .ok g3 => !(g3.blockersOf a.id).isEmpty && !(g3.blockersOf b.id).isEmpty
      | .error _ => false
  -- Scenario 2 (menace vs. two 1-blocker requirements):
  -- Attacker M (menace, must be blocked, needs 2), Attackers B1 & B2 (must be blocked, need 1 each);
  -- Defender has 2 blockers X and Y. Blocking M obeys 1 requirement; blocking B1 and B2 obeys 2!
  let attM : CardDef := fromOracle ["Menace Must", "{2}{R}", "Creature — Mutant", "3/3",
    "Menace", "Menace Must must be blocked if able."]
  let attB1 : CardDef := fromOracle ["Must B1", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B1 must be blocked if able."]
  let attB2 : CardDef := fromOracle ["Must B2", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B2 must be blocked if able."]
  let gM0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent tmtCardMain
    attM ⟨0⟩ ⟨0⟩) attB1 ⟨0⟩ ⟨0⟩) attB2 ⟨0⟩ ⟨0⟩) blkX ⟨1⟩ ⟨1⟩) blkY ⟨1⟩ ⟨1⟩
  let gM1 := passBoth (skipTo gM0 .beginningOfCombat 80)
  let m := namedPermanent gM1 "Menace Must"
  let b1 := namedPermanent gM1 "Must B1"
  let b2 := namedPermanent gM1 "Must B2"
  let xm := namedPermanent gM1 "Reach X"
  let ym := namedPermanent gM1 "Ground Y"
  let gM2 := skipToPending (mustApply gM1 ⟨0⟩ (.declareAttackers #[m.id, b1.id, b2.id])) .declareBlockers 80
  let menaceOnlyRejected := !(gM2.apply ⟨1⟩ (.declareBlockers #[(xm.id, m.id), (ym.id, m.id)])).isOk
  let twoSinglesAccepted := (gM2.apply ⟨1⟩ (.declareBlockers #[(xm.id, b1.id), (ym.id, b2.id)])).isOk
  let aiObeysTwo := match Agent.choose gM2 ⟨1⟩ with
    | none => false
    | some act =>
      match gM2.apply ⟨1⟩ act with
      | .ok gM3 => !(gM3.blockersOf b1.id).isEmpty && !(gM3.blockersOf b2.id).isEmpty
      | .error _ => false
  suboptimalRejected && optimalAccepted && aiObeysBoth &&
    menaceOnlyRejected && twoSinglesAccepted && aiObeysTwo

/-! ### PR Review Regression: CR 508.3b `Party Dude` Level 3 triggers when attacking an opponent's planeswalker -/

#guard
  let testPw : CardDef := fromOracle ["Test Walker", "{3}{U}", "Legendary Planeswalker — Jace",
    "Loyalty: 4", "+1: Draw a card."]
  let g0 := addToHand (addToHand (addToHand (addPermanent (addPermanent (addPermanent
    (everyColor tmtCardMain ⟨0⟩ 10) partyDude ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    testPw ⟨1⟩ ⟨1⟩) mountain ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let g1 := g0.recordPutCounters (namedPermanent g0 "Test Walker").id .loyalty 4
  let pd := namedPermanent g1 "Party Dude"
  let g2 := Idle.settle (activateId g1 pd.id 0) 40
  let g3 := Idle.settle (activateId g2 pd.id 1) 40
  let gC := passBoth (skipTo g3 .beginningOfCombat 80)
  let bears := namedPermanent gC "Grizzly Bears"
  let pwObj := namedPermanent gC "Test Walker"
  -- Attack opponent's PLANESWALKER (not opponent directly): CR 508.3b triggers Party Dude Level 3!
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[bears.id] none #[] #[some pwObj.id])
  let gRes := match gAtt.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gAtt ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle gAtt 40
  -- Hand has 3 cards -> Grizzly Bears (2/2) gets +3/+3 -> 5/5!
  gRes.power (namedPermanent gRes "Grizzly Bears") == 5 &&
    gRes.toughness (namedPermanent gRes "Grizzly Bears") == 5

end Mtg.Engine.Tests.TeenageMutantNinjaTurtles
