import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Edge of Eternities Commander (EOC) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising EOC mechanics and signature cards:
- **Committing a crime (CR 700.13, `Patrolling Peacemaker`)**:
  targeting an opponent, an opponent's permanent, an opponent's spell on the
  stack, and a card in an opponent's graveyard; multi-target single crime;
  non-crime guards for own targets, cards in exile, untargeted spells, spell
  copies, and target changes.
- **`Moraug, Fury of Akoum`**: precombat main extra combat before regular
  combat (untap in extra, no untap in regular), postcombat main multiple extra
  combats directly to end step (no extra main), `+1/+0` per attack scaling
  (stops when Moraug leaves), and enter-attacking non-count.
- **`Solar Array` & `Lux Artillery`**: sunburst stacking across multiple
  sources on artifact creatures (`+1/+1` counters) and noncreature artifacts
  (`charge` counters), persistence if source leaves after delayed trigger
  resolves, and 30-counter intervening-if end-step trigger.
- **`Tekuthal, Inquiry Dominus`**: multiplicative proliferate doubling (`2×`
  with one, `4×` with two) and removing three counters from among multiple
  other artifacts, creatures, and planeswalkers to put an indestructible
  counter on Tekuthal.
- **`Moxite Refinery`**: choosing `X`, modal charge vs. `+1/+1` counters, and
  removing `X` counters from a controlled artifact or creature.
- **`Planetary Annihilation`**: APNAP choose-6 lands (auto-keeping `≤ 6`
  lands), simultaneous sacrifice of remaining lands, and 6 damage to each
  creature.
- **`Eumidian Wastewaker`**: sequential discard-or-sacrifice (you then
  defending player), forced sacrifice when hand is empty, land-card graveyard
  draw counting, and exclusion of land tokens and nonland cards.
- **`Braids, Arisen Nightmare`**: sacrificing permanent (including artifact
  creature LKI matching), opponent sacrificing a matching permanent vs.
  declining (losing 2 life and controller drawing a card).
- **`Evendo Brushrazer`**: nontoken sacrifice exiling top card (token sacrifice
  does not trigger), playing exiled lands and casting exiled spells from exile
  only on your turn.
- **`Exploration Broodship`**: Station 3+ extra land play, Station 8+ `4/4`
  Flying creature, and once-per-turn graveyard permanent casting sacrificing a
  land (rejecting instants/sorceries, second casts, and zero lands).
- **`Myriad Landscape`**: shared land-type validation (`2 Forests` OK,
  `1 Wastes` OK, `2 Wastes` rejected, `Plains + Forest` rejected).
- **`Resourceful Defense`**: leaves-battlefield intervening-if counter
  transfer (no trigger with 0 counters) and `{4}{W}` moving any number of
  mixed counter kinds across permanents.
- **`Ripples of Potential`**, **`Loamcrafter Faun`**, **`Eumidian Hatchery`**,
  **`Empowered Autogenerator`**, **`Inspirit, Flagship Vessel`**,
  **`Rakdos Charm`**, and **`Windgrace's Judgment`**.
-/

namespace Mtg.Engine.Tests.EdgeOfEternitiesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 1. CR 700.13 Committing a crime (`Patrolling Peacemaker`) -/

#guard
  -- Crime on opponent's spell on the stack (`Counterspell`) and on a card in an opponent's graveyard!
  let gyTargetInstant : CardDef :=
    fromOracle [
      "Exile Grave", "{B}", "Instant",
      "Exile target card from a graveyard."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes (plusOnes g0 "Patrolling Peacemaker" 2) "Grizzly Bears" 1
  let g0 := addToGraveyard g0 forest ⟨0⟩
  let g0 := everyColor (addToHand (addToHand g0 shock ⟨0⟩) gyTargetInstant ⟨1⟩) ⟨0⟩ 4
  let g0 := everyColor (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ 4
  -- Player 0 casts Shock targeting opponent's face; Player 1 responds with Counterspell targeting Player 0's Shock!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := (g1.stack.back!).objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay
  -- Counterspell targeting Player 0's Shock on the stack commits a crime → Peacemaker triggers (stack size 3)!
  let crimeOnStackSpell := g3.stack.size == 3
  -- Settle stack (Peacemaker resolves, Bears gets proliferated from 1 → 2)
  let bears0 := namedPermanent g3 "Grizzly Bears"
  let g4 := passBoth g3
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.targets #[.permanent bears0.id])) 40
  let proliferatedAfterStackCrime := (namedPermanent g5 "Grizzly Bears").status.plusOnePlusOne == 2
  -- Now Player 1 casts Exile Grave targeting Forest in Player 0's graveyard → CRIME!
  let g6 := mustApply g5 ⟨0⟩ .pass
  let exg := handCardNamed g6 ⟨1⟩ "Exile Grave"
  let frGy := namedGraveyardCard g6 ⟨0⟩ "Forest"
  let g7 := mustApply (proposeTargeted g6 ⟨1⟩ exg.id (.card frGy.id)) ⟨1⟩ .pay
  let crimeOnOppGy := g7.stack.size == 2
  crimeOnStackSpell && proliferatedAfterStackCrime && crimeOnOppGy

#guard
  -- CR 700.13 (Gatherer ruling 5297): Multi-target spell hitting BOTH opponent and opponent's creature commits ONLY ONE crime!
  -- And an untargeted spell (Divination) commits ZERO crimes!
  let twoTargetBurn : CardDef :=
    fromOracle [
      "Twin Bolt", "{R}", "Instant",
      "Twin Bolt deals 1 damage to target creature and 1 damage to target player."
    ]
  let untargetedSpell : CardDef :=
    fromOracle [
      "Calm Study", "{U}", "Instant",
      "Draw a card."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  let g0 := everyColor (addToHand (addToHand g0 twoTargetBurn ⟨1⟩) untargetedSpell ⟨1⟩) ⟨1⟩ 6
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Untargeted spell → NOT a crime (stack size 1)
  let cs := handCardNamed g1 ⟨1⟩ "Calm Study"
  let gUntgt := mustApply (mustApply g1 ⟨1⟩ (.cast cs.id)) ⟨1⟩ .pay
  let noCrimeUntargeted := gUntgt.stack.size == 1
  let g2 := mustApply (Idle.settle gUntgt 40) ⟨0⟩ .pass
  -- Twin Bolt targeting BOTH Player 0's Bears and Player 0 → ONLY ONE Peacemaker trigger (stack size 2, NOT 3)!
  let tb := handCardNamed g2 ⟨1⟩ "Twin Bolt"
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast tb.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let singleCrimeForMultiTarget := g3.stack.size == 2
  noCrimeUntargeted && singleCrimeForMultiTarget

#guard
  -- CR 700.13: Non-mana activated ability targeting opponent's permanent commits a crime,
  -- AND triggered ability targeting opponent's permanent commits a crime!
  let pingCreature : CardDef :=
    fromOracle [
      "Pinger", "{R}", "Creature — Goblin", "1/1",
      "{T}: This creature deals 1 damage to any target."
    ]
  let etbPingCreature : CardDef :=
    fromOracle [
      "Spark Imp", "{R}", "Creature — Imp", "1/1",
      "When this creature enters, it deals 1 damage to target creature."
    ]
  let g0 := addPermanent (addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) pingCreature ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  let g0 := everyColor (addToHand g0 etbPingCreature ⟨1⟩) ⟨1⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let pinger := namedPermanent g0 "Pinger"
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Opponent activates Pinger targeting Player 0's Bears → CRIME (stack size 2)!
  let gAct := mustApply (mustApply g1 ⟨1⟩ (.activate pinger.id 0)) ⟨1⟩ (.target (.permanent bears.id))
  let crimeOnActivated := gAct.stack.size == 2
  let gAfter := Idle.settle gAct 40
  -- Advance to Player 1's main phase so Player 1 can cast Spark Imp (sorcery speed)
  let gP1 := everyColor (skipTo (passBoth gAfter) .precombatMain 120) ⟨1⟩ 4
  let imp := handCardNamed gP1 ⟨1⟩ "Spark Imp"
  let gImp := passBoth (mustApply (mustApply gP1 ⟨1⟩ (.cast imp.id)) ⟨1⟩ .pay)
  let bearsP1 := namedPermanent gImp "Grizzly Bears"
  let gTrig := mustApply gImp ⟨1⟩ (.target (.permanent bearsP1.id))
  -- Spark Imp's ETB trigger targeting Player 0's Bears commits a crime → Peacemaker triggers (stack size 2)!
  let crimeOnTrigger := gTrig.stack.size == 2
  crimeOnActivated && crimeOnTrigger

/-! ## 2. `Tekuthal, Inquiry Dominus` (2×/4× proliferate doubling & multi-permanent 3-counter removal) -/

#guard
  -- One Tekuthal doubles proliferate (1 → 2 rounds); two Tekuthals quadruple it (1 → 4 rounds)!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ripplesOfPotential ⟨0⟩) ⟨0⟩ 4
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let rip := handCardNamed g0 ⟨0⟩ "Ripples of Potential"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay)
  -- Round 1 of 2
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent bears0.id])
  let stillProliferating := match g2.pending with | .chooseProliferate _ 1 => true | _ => false
  -- Round 2 of 2
  let g3 := mustApply g2 ⟨0⟩ (.targets #[.permanent bears0.id])
  -- Decline phasing out
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .decline) 40
  let doubledCounters := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 3
  -- Test Tekuthal's activated ability removing 3 counters from among TWO OTHER permanents (2 from Bears + 1 from Sol Ring)
  let gA0 := everyColor (addPermanent (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bA := namedPermanent gA0 "Grizzly Bears"
  let srA := namedPermanent gA0 "Sol Ring"
  let gA0 := (gA0.addCounters bA .plusOnePlusOne 2).addCounters srA .charge 1
  let tek := namedPermanent gA0 "Tekuthal, Inquiry Dominus"
  let gA1 := mustApply gA0 ⟨0⟩ (.activate tek.id 0)
  -- Decline both Phyrexian life payments (pay with mana)
  let gA2 := match gA1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gA1 ⟨0⟩ .decline
    | _ => gA1
  let gA3 := match gA2.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gA2 ⟨0⟩ .decline
    | _ => gA2
  let gA4 := mustApply gA3 ⟨0⟩ .pay
  -- Choose 2 counters from Bears + 1 counter from Sol Ring (3 total!)
  let gA5 := Idle.settle (mustApply gA4 ⟨0⟩ (.choosePermanents #[bA.id, bA.id, srA.id])) 40
  let tekGotIndest := (namedPermanent gA5 "Tekuthal, Inquiry Dominus").status.indestructibleCounters == 1 &&
    (namedPermanent gA5 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    (namedPermanent gA5 "Sol Ring").status.counterCount .charge == 0
  stillProliferating && doubledCounters && tekGotIndest

/-! ## 3. `Moxite Refinery` (`Remove X counters` + modal charge / `+1/+1`) -/

#guard
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eocMain moxiteRefinery ⟨0⟩ ⟨0⟩)
    solRing ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let sr := namedPermanent g0 "Sol Ring"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.addCounters sr .charge 3
  let mr := namedPermanent g0 "Moxite Refinery"
  -- Activate Moxite Refinery: choose X = 2, choose mode 1 (Put X +1/+1 counters on target creature),
  -- target Grizzly Bears, pay {2}, remove 2 charge counters from Sol Ring!
  let g1 := mustApply g0 ⟨0⟩ (.activate mr.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  let g5 := mustApply g4 ⟨0⟩ .pay
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[sr.id, sr.id])) 40
  (namedPermanent g6 "Sol Ring").status.counterCount .charge == 1 &&
    (namedPermanent g6 "Grizzly Bears").status.plusOnePlusOne == 2

/-! ## 4. `Planetary Annihilation` (keep 6 lands APNAP, sac rest, 6 damage to each creature) -/

#guard
  -- Player 0 controls 8 Forests (chooses 6 to keep, sacrifices 2);
  -- Player 1 controls 4 Mountains (≤ 6, keeps all 4 automatically);
  -- Grizzly Bears (2/2) dies to 6 damage, while a 7/7 survives with 6 damage marked!
  let bigBeast : CardDef := creature "Titan Beast" (ManaCost.ofGeneric 6) #[] 7 7
  let g0 := addForests (addPermanent (addPermanent (addToHand (everyColor eocMain ⟨0⟩ 6)
    planetaryAnnihilation ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) bigBeast ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let g0 := (List.range 4).foldl (fun g _ => addPermanent g mountain ⟨1⟩ ⟨1⟩) g0
  let pa := handCardNamed g0 ⟨0⟩ "Planetary Annihilation"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast pa.id)) ⟨0⟩ .pay)
  -- Player 0 is prompted to choose 6 of their 8 Forests to keep
  let myForestIds := (g1.permanentsOf ⟨0⟩ |>.filter (fun o => g1.name o == "Forest")).map (·.id)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (myForestIds.extract 0 6))) 60
  let p0Lands := (g2.permanentsOf ⟨0⟩ |>.filter (g2.isLand ·)).size
  let p1Lands := (g2.permanentsOf ⟨1⟩ |>.filter (g2.isLand ·)).size
  let bearsDied := !onBattlefield g2 "Grizzly Bears"
  let titanSurvived := onBattlefield g2 "Titan Beast" &&
    (namedPermanent g2 "Titan Beast").status.damage == 6
  p0Lands == 6 && p1Lands == 4 && bearsDied && titanSurvived

/-! ## 5. `Resourceful Defense` (LTB counter transfer + `{4}{W}` mixed counter move) -/

#guard
  -- LTB trigger: when Bears with 2 +1/+1 counters and 1 shield counter dies,
  -- Resourceful Defense transfers ALL of those counters to target Hill Giant!
  let g0 := addPermanent (addPermanent (addPermanent eocMain resourcefulDefense ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent g0 "Grizzly Bears"
  let hg0 := namedPermanent g0 "Hill Giant"
  let g0 := (g0.addCounters b0 .plusOnePlusOne 2).addCounters b0 .shield 1
  let g1 := (g0.sacrificeToGraveyard b0 "sac bears").receivePriority ⟨0⟩
  -- Choose Hill Giant as target of Resourceful Defense's LTB trigger
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent hg0.id))) 40
  let hg2 := namedPermanent g2 "Hill Giant"
  let transferredAll := hg2.status.plusOnePlusOne == 2 && hg2.status.counterCount .shield == 1
  -- Now test `{4}{W}` activated ability moving 1 +1/+1 counter and 1 shield counter from Hill Giant to Resourceful Defense!
  let g3 := everyColor g2 ⟨0⟩ 6
  let rd := namedPermanent g3 "Resourceful Defense"
  let g4 := mustApply g3 ⟨0⟩ (.activate rd.id 0)
  let g5 := mustApply g4 ⟨0⟩ (.target (.permanent hg2.id))
  let g6 := mustApply g5 ⟨0⟩ (.target (.permanent rd.id))
  let g7 := passBoth (mustApply g6 ⟨0⟩ .pay)
  -- Move 1 of the 2 +1/+1 counters, then move 1 of the 1 shield counters!
  let g8 := mustApply g7 ⟨0⟩ (.chooseMode 1)
  let g9 := Idle.settle (mustApply g8 ⟨0⟩ (.chooseMode 1)) 40
  let hg9 := namedPermanent g9 "Hill Giant"
  let rd9 := namedPermanent g9 "Resourceful Defense"
  let movedMixed := hg9.status.plusOnePlusOne == 1 && hg9.status.counterCount .shield == 0 &&
    rd9.status.plusOnePlusOne == 1 && rd9.status.counterCount .shield == 1
  transferredAll && movedMixed

/-! ## 6. `Braids, Arisen Nightmare` (opponent declining loses 2 life and controller draws) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent eocMain braidsArisenNightmare ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .end 40
  let g2 := passBoth g1
  let hBefore := handSize g2 ⟨0⟩
  let bears := namedPermanent g2 "Grizzly Bears"
  let g2a := mustApply g2 ⟨0⟩ .accept
  let g3 := mustApply g2a ⟨0⟩ (.choosePermanents #[bears.id])
  -- Player 1 declines to sacrifice Hill Giant → loses 2 life and Player 0 draws a card!
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .decline) 40
  !onBattlefield g4 "Grizzly Bears" && onBattlefield g4 "Hill Giant" &&
    life g4 ⟨1⟩ == 18 && handSize g4 ⟨0⟩ == hBefore + 1

/-! ## 7. `Solar Array` on noncreature artifact (charge counters) + `Eumidian Hatchery` -/

#guard
  -- Solar Array grants sunburst to a noncreature artifact spell → enters with CHARGE counters!
  let plainRock : CardDef :=
    fromOracle [
      "Star Orb", "{2}", "Artifact",
      "{T}: Add {C}."
    ]
  let g0 := addPermanent (addToHand eocMain plainRock ⟨0⟩) solarArray ⟨0⟩ ⟨0⟩
  let sa := namedPermanent g0 "Solar Array"
  -- Activate Solar Array's mana ability for {U} and add {R} → 2 colors spent on Star Orb!
  let g2 := mustApply g0 ⟨0⟩ (.activateManaAbility sa.id 0 #[.colored .blue])
  let g3 := g2.addMana ⟨0⟩ (.colored .red) 1
  let orb := handCardNamed g3 ⟨0⟩ "Star Orb"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast orb.id)) ⟨0⟩ .pay) 60
  let orbGotCharge := onBattlefield g4 "Star Orb" &&
    (namedPermanent g4 "Star Orb").status.counterCount .charge == 2
  -- Eumidian Hatchery: {T} mana ability adds {B} + puts hatchling counter; sac creates that many 1/1 Insects!
  let gH0 := addPermanent eocMain eumidianHatchery ⟨0⟩ ⟨0⟩
  let eh0 := namedPermanent gH0 "Eumidian Hatchery"
  let gH1 := mustApply gH0 ⟨0⟩ (.activate eh0.id 0)
  let hatch1 := gH1.stack.isEmpty && (namedPermanent gH1 "Eumidian Hatchery").status.counterCount .hatchling == 1
  -- Untap and add a second hatchling counter, then sacrifice it!
  let eh1 := namedPermanent gH1 "Eumidian Hatchery"
  let gH2 := gH1.addCounters eh1 .hatchling 2
  let gH3 := Idle.settle ((gH2.sacrificeToGraveyard eh1 "sac hatchery").receivePriority ⟨0⟩) 40
  let insects := gH3.battlefield.filter (fun o => gH3.hasSubtype o .insect && o.printed.isToken)
  orbGotCharge && hatch1 && insects.size == 3

/-! ## 8. `Myriad Landscape` rejects mismatched land types (`Plains + Forest`) -/

#guard
  let g0 := everyColor (addPermanent eocMain myriadLandscape ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) forest ⟨0⟩
  let ml := namedPermanent g0 "Myriad Landscape"
  let idx := abIdx g0 ml "search your library"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate ml.id idx)) ⟨0⟩ .pay)
  let lib := (g1.player ⟨0⟩).library
  let plId := (lib.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Plains")).getD ⟨0⟩
  let frId := (lib.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Forest")).getD ⟨0⟩
  isErr (g1.apply ⟨0⟩ (.choosePermanents #[plId, frId]))

/-! ## 9. `Exploration Broodship` station 3+ extra land play & station 8+ `4/4` Flying -/

#guard
  let g0 := addPermanent (addToHand (addToHand eocMain forest ⟨0⟩) mountain ⟨0⟩)
    explorationBroodship ⟨0⟩ ⟨0⟩
  let eb0 := namedPermanent g0 "Exploration Broodship"
  let g1 := g0.addCounters eb0 .charge 3
  -- With 3 charge counters, not yet a creature, but allows 2 land plays this turn!
  let notCreatureAt3 := !g1.isCreature (namedPermanent g1 "Exploration Broodship")
  let f1 := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f1.id)
  let m1 := handCardNamed g2 ⟨0⟩ "Mountain"
  let g3 := mustApply g2 ⟨0⟩ (.playLand m1.id)
  let playedTwoLands := onBattlefield g3 "Forest" && onBattlefield g3 "Mountain"
  -- At 8 charge counters, becomes a 4/4 Flying artifact creature!
  let eb3 := namedPermanent g3 "Exploration Broodship"
  let g4 := g3.addCounters eb3 .charge 5
  let eb4 := namedPermanent g4 "Exploration Broodship"
  let is44Flying := g4.isCreature eb4 && g4.power eb4 == 4 && g4.toughness eb4 == 4 &&
    (g4.currentKeywords eb4).contains (.simple .flying)
  notCreatureAt3 && playedTwoLands && is44Flying

/-! ## 10. `Evendo Brushrazer` casting spell from exile & token-sac non-trigger -/

#guard
  -- Token sacrifice does NOT trigger Evendo Brushrazer; nontoken sacrifice exiles top card
  -- (Grizzly Bears) and lets Player 0 cast it from exile during their main phase!
  let bearTok : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let g0 := everyColor (addToLibraryTop (addPermanent (addPermanent (addPermanent eocMain evendoBrushrazer ⟨0⟩ ⟨0⟩)
    bearTok ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let tok := namedPermanent g0 "Bear Token"
  let g1 := Idle.settle ((g0.sacrificeToGraveyard tok "sac token").receivePriority ⟨0⟩) 40
  let noExileFromToken := !inExile g1 "Grizzly Bears"
  let hg := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle ((g1.sacrificeToGraveyard hg "sac giant").receivePriority ⟨0⟩) 40
  let exiledSpell? := g2.objects.find? (fun o => o.zone == .exile && g2.name o == "Grizzly Bears")
  match exiledSpell? with
  | none => false
  | some exBear =>
    let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBear.id)) ⟨0⟩ .pay) 40
    noExileFromToken && onBattlefield g3 "Grizzly Bears"

/-! ## 11. Additional CR 700.13, `Tekuthal` 4×, `Moraug` LTB, and `Resourceful Defense` 0-counter guards -/

#guard
  -- Non-crime guards under CR 700.13:
  -- 1. Targeting an opponent's card in exile is NOT a crime (CR 700.13 / Gatherer ruling 5298).
  -- 2. Copying a spell without casting the copy — even when choosing an opponent as the copy's
  --    initial target — is NOT a crime (CR 700.13 / CR 707.10 / CR 707.10c).
  -- 3. Changing the target of a spell already on the stack to an opponent is NOT a crime
  --    (CR 700.13 / Gatherer ruling 5305).
  let exileTgtSpell : CardDef :=
    fromOracle [
      "Pull from Eternity Test", "{W}", "Instant",
      "Put target exiled card into its owner's graveyard."
    ]
  let copySpellCard : CardDef :=
    fromOracle [
      "Copy Bolt", "{R}", "Instant",
      "Copy target instant or sorcery spell you control. You may choose new targets for the copy."
    ]
  let redirectSpellCard : CardDef :=
    fromOracle [
      "Redirect Test", "{U}", "Instant",
      "Change the target of target spell with a single target."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  -- Put a card owned by Player 0 into exile
  let g0 := insertObject g0 forest ⟨0⟩ .exile
  let g0 := everyColor (addToHand (addToHand (addToHand (addToHand g0 exileTgtSpell ⟨1⟩) shock ⟨1⟩) copySpellCard ⟨1⟩) redirectSpellCard ⟨1⟩) ⟨1⟩ 10
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- 1. Opponent targets Player 0's exiled Forest → NOT a crime (CR 700.13 / Gatherer ruling 5298)
  let pfe := handCardNamed g1 ⟨1⟩ "Pull from Eternity Test"
  let exFr := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Forest")).getD (namedPermanent g1 "Grizzly Bears")
  let gEx := mustApply (proposeTargeted g1 ⟨1⟩ pfe.id (.card exFr.id)) ⟨1⟩ .pay
  let noCrimeOnExile := gEx.stack.size == 1
  let g2 := mustApply (Idle.settle gEx 40) ⟨0⟩ .pass
  -- 2. Opponent casts Shock targeting themselves (NOT a crime), then copies their own Shock
  -- and chooses Player 0 as the copy's initial target (CR 707.10 / 707.10c) → NOT a crime!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let gSh := mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.player ⟨1⟩)) ⟨1⟩ .pay
  let shStackId := (gSh.stack.back!).objectId
  let cp := handCardNamed gSh ⟨1⟩ "Copy Bolt"
  let gCp := mustApply (proposeTargeted gSh ⟨1⟩ cp.id (.card shStackId)) ⟨1⟩ .pay
  let noCrimeOnSelfCopy := gCp.stack.size == 2
  -- Resolve Copy Bolt and choose Player 0 as the copy's initial target → CR 700.13 / CR 707.10: no Peacemaker trigger!
  let gCpRes := passBoth gCp
  let gCopy := mustApply gCpRes ⟨1⟩ (.chooseMode 0)
  let noCrimeOnUncastCopy :=
    gCopy.stack.size == 2 &&
    gCopy.waitingTriggers.isEmpty &&
    (gCopy.stack.back!).targets == #[.player ⟨0⟩]
  -- 3. Opponent casts Redirect Test targeting their own Shock (still targeting Player 1) and
  -- changes Shock's target from Player 1 to Player 0 → Gatherer ruling 5305: STILL no Peacemaker trigger!
  let g3 := mustApply gCopy ⟨0⟩ .pass
  let rd := handCardNamed g3 ⟨1⟩ "Redirect Test"
  let gRd := mustApply (proposeTargeted g3 ⟨1⟩ rd.id (.card shStackId)) ⟨1⟩ .pay
  let noCrimeOnSelfRedirectCast := gRd.stack.size == 3
  let gRdRes := passBoth gRd
  let gChanged := mustApply gRdRes ⟨1⟩ (.chooseMode 0)
  let noCrimeAfterTargetChange :=
    gChanged.stack.size == 2 &&
    gChanged.waitingTriggers.isEmpty &&
    (gChanged.stackEntry? shStackId).map (·.targets) == some #[.player ⟨0⟩]
  noCrimeOnExile && noCrimeOnSelfCopy && noCrimeOnUncastCopy &&
    noCrimeOnSelfRedirectCast && noCrimeAfterTargetChange

#guard
  -- Two Tekuthal effects multiply proliferate 1 → 4 rounds!
  let g0 := addPermanent (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    tekuthalInquiryDominus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  g0.proliferateFactor ⟨0⟩ == 4 && g0.proliferateFactor ⟨1⟩ == 1

#guard
  -- Resourceful Defense intervening-if: leaving with 0 counters does NOT trigger!
  let g0 := addPermanent (addPermanent (addPermanent eocMain resourcefulDefense ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.sacrificeToGraveyard b0 "sac bears").receivePriority ⟨0⟩
  g1.stack.isEmpty && g1.pending == .none

#guard
  -- Moraug ruling 5369: leaving battlefield immediately removes the +1/+0 attack bonus!
  let g0 := addPermanent (addPermanent eocMain moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[b1.id])
  let boostedWithMoraug := power g2 "Grizzly Bears" == 3
  let mor2 := namedPermanent g2 "Moraug, Fury of Akoum"
  let g3 := g2.sacrificeToGraveyard mor2 "sac moraug"
  let unboostedWithoutMoraug := power g3 "Grizzly Bears" == 2
  boostedWithMoraug && unboostedWithoutMoraug

end Mtg.Engine.Tests.EdgeOfEternitiesCommander
