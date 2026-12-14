import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet

/-! ## Consolidated from `EocOracleTests.lean` -/

-- Merged from EocOracleTests.lean
/-!
# Edge of Eternities Commander (EOC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Commander* (EOC)
is recorded in `uniqueOracleRulings`. Full EOC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOC rulings live in `Mtg.Engine.EocOracleTests2`,
`Mtg.Engine.EocOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesCommander`.
-/

namespace Mtg.Engine.EocRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8241
#guard uniqueEocOracleRulingCount == 291
#guard uniqueEocOracleRulings.all (fun r => (eocRuling r.id).id == r.id)
#guard uniqueEocOracleRulings.all (fun r => r.sets.any (· == "eoc"))
#guard (uniqueEocOracleRulings.filter (fun r => r.id ≥ 5295)).size == 126

end Mtg.Engine.EocRulingTests.Part1

-- Merged from EocOracleTests2.lean
/-
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5295–5357` (plus shared EOC rulings).
-/

namespace Mtg.Engine.EocRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain2 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5295, 5348 — `Moraug, Fury of Akoum` (enter attacking, precombat extra combat) -/

#guard
  -- 5348: Landfall during precombat main phase inserts an extra combat phase (untapping creatures)
  -- BEFORE the regular combat phase (which does NOT untap creatures)!
  let g0 := addPermanent (addPermanent (addToHand eocMain2 mountain ⟨0⟩) moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.becomeTapped bears0
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand mtn.id)) 40
  -- Advance past precombat main into the extra combat phase: Bears untaps at beginning of combat!
  let g2 := skipToPending g1 .declareAttackers 40
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let untapInExtra := !bears2.status.tapped
  -- Attack with Grizzly Bears in the extra combat: gets +1/+0 (3 power) and deals 3 damage!
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[bears2.id])
  let g4 := skipTo g3 .beginningOfCombat 60
  -- Regular combat follows immediately after extra combat WITHOUT untapping Bears!
  let bears4 := namedPermanent g4 "Grizzly Bears"
  let stillTappedInRegular := bears4.status.tapped && life g4 ⟨1⟩ == 17
  untapInExtra && stillTappedInRegular

/-! ## 5296, 5306 — `Ripples of Potential` (phased-out tokens phase back in; choices remembered) -/

#guard
  -- 5296: Proliferate a token with a +1/+1 counter via Ripples of Potential, phase it out,
  -- and verify it phases back in on the controller's next untap step with 2 +1/+1 counters!
  let tokDef : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let g0 := everyColor (addToHand (addPermanent eocMain2 tokDef ⟨0⟩ ⟨0⟩) ripplesOfPotential ⟨0⟩) ⟨0⟩ 3
  let g0 := plusOnes g0 "Bear Token" 1
  let tok0 := namedPermanent g0 "Bear Token"
  let rip := handCardNamed g0 ⟨0⟩ "Ripples of Potential"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay)
  -- Choose Bear Token to proliferate
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent tok0.id])
  -- Choose Bear Token to phase out
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[tok0.id])) 40
  let phasedOutNow := !onBattlefield g3 "Bear Token"
  let gNext := advanceToPlayerMain2 g3 ⟨0⟩
  let phasedBackIn := onBattlefield gNext "Bear Token" &&
    (namedPermanent gNext "Bear Token").status.plusOnePlusOne == 2
  phasedOutNow && phasedBackIn

/-! ## 5297, 5298, 5305, 5310 — `Patrolling Peacemaker` (CR 700.13 Committing a crime) -/

#guard
  -- 5298: Opponent casting Shock targeting Player 0's creature commits a crime → Patrolling Peacemaker triggers!
  -- Targeting opponent's OWN creature does NOT commit a crime!
  let g0 := addPermanent (addPermanent (addPermanent eocMain2 patrollingPeacemaker ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := plusOnes (plusOnes g0 "Patrolling Peacemaker" 2) "Grizzly Bears" 1
  let g0 := everyColor (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 4
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let giant0 := namedPermanent g0 "Hill Giant"
  -- Pass priority to Player 1
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Player 1 casts Shock targeting their OWN Hill Giant → NOT a crime (Peacemaker does NOT trigger)
  let shOwn := handCardNamed g1 ⟨1⟩ "Shock"
  let gOwn := mustApply (proposeTargeted g1 ⟨1⟩ shOwn.id (.permanent giant0.id)) ⟨1⟩ .pay
  let noTriggerOnOwn := gOwn.stack.size == 1
  let gAfterOwn := Idle.settle gOwn 40
  -- Pass priority to Player 1 again; Player 1 casts Shock targeting Player 0's face → CRIME!
  let g2 := mustApply gAfterOwn ⟨0⟩ .pass
  let shCrime := handCardNamed g2 ⟨1⟩ "Shock"
  let gCrime := mustApply (proposeTargeted g2 ⟨1⟩ shCrime.id (.player ⟨0⟩)) ⟨1⟩ .pay
  -- Stack has BOTH Shock and Patrolling Peacemaker's proliferate trigger!
  let triggeredOnCrime := gCrime.stack.size == 2
  -- Resolve Peacemaker's trigger (choose Bears to proliferate), then Shock resolves
  let g3 := passBoth gCrime
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.targets #[.permanent bears0.id])) 40
  let proliferated := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 2
  noTriggerOnOwn && triggeredOnCrime && proliferated

/-! ## 5299, 5308, 5320, 5321, 5344, 5345, 5346 — `Phyrexian Metamorph` -/

#guard
  -- 5320 / 5308: Phyrexian Metamorph copying Sol Ring (noncreature artifact) is NOT a creature
  -- and does NOT copy tapped status!
  let g0 := everyColor (addToHand (addPermanent eocMain2 solRing ⟨0⟩ ⟨0⟩) phyrexianMetamorph ⟨0⟩) ⟨0⟩ 6
  let sr0 := namedPermanent g0 "Sol Ring"
  let g0 := g0.becomeTapped sr0
  let pm := handCardNamed g0 ⟨0⟩ "Phyrexian Metamorph"
  let g1 := mustApply g0 ⟨0⟩ (.cast pm.id)
  -- Pay Phyrexian {U/P} with mana (decline life payment) if prompted, then pay
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g1 ⟨0⟩ .decline
    | _ => g1
  let g3 := passBoth (mustApply g2 ⟨0⟩ .pay)
  -- Choose Sol Ring to copy
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[sr0.id])) 40
  let rings := g4.battlefield.filter (fun o => g4.name o == "Sol Ring")
  rings.size == 2 && rings.all (fun o => g4.isArtifact o && !g4.isCreature o) &&
    rings.any (fun o => !o.status.tapped)

/-! ## 5300, 5333, 5335, 5337, 5339, 5340, 5342, 5353 — `God-Eternal Bontu` -/

#guard
  -- 5300: God-Eternal Bontu can sacrifice 0 permanents on ETB and draws 0 cards.
  let g0 := everyColor (addToHand (addPermanent eocMain2 grizzlyBears ⟨0⟩ ⟨0⟩) godEternalBontu ⟨0⟩) ⟨0⟩ 6
  let bontu := handCardNamed g0 ⟨0⟩ "God-Eternal Bontu"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bontu.id)) ⟨0⟩ .pay)
  let hBefore := handSize g1 ⟨0⟩
  -- Trigger resolves → decline / choose 0 permanents to sacrifice
  let g2 := Idle.settle (passBoth g1) 40
  let g3 := match g2.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g2 p .decline) 40
    | _ => g2
  onBattlefield g3 "God-Eternal Bontu" && onBattlefield g3 "Grizzly Bears" &&
    handSize g3 ⟨0⟩ == hBefore

/-! ## 5301 — `Deepglow Skate` (doubles each kind of counter) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eocMain2 grizzlyBears ⟨0⟩ ⟨0⟩) deepglowSkate ⟨0⟩) ⟨0⟩ 6
  let b0 := namedPermanent g0 "Grizzly Bears"
  let g0 := (g0.addCounters b0 .plusOnePlusOne 2).addCounters b0 .charge 3
  let skate := handCardNamed g0 ⟨0⟩ "Deepglow Skate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast skate.id)) ⟨0⟩ .pay)
  -- Target Bears with Deepglow Skate's ETB trigger
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent b0.id])) 40
  let b2 := namedPermanent g2 "Grizzly Bears"
  b2.status.plusOnePlusOne == 4 && b2.status.counterCount .charge == 6

/-! ## 5302, 5303, 5304, 5307, 5309, 5311–5319 — EOC rulings check batch -/

#guard
  -- 5307: Empowered Autogenerator's ability is a mana ability (adds charge counter + mana immediately, stack stays empty!)
  let g0 := addPermanent eocMain2 empoweredAutogenerator ⟨0⟩ ⟨0⟩
  let gen := namedPermanent g0 "Empowered Autogenerator"
  let g1 := mustApply g0 ⟨0⟩ (.activate gen.id 0)
  let g2 := match g1.pending with
    | .resolutionChoice p _ => mustApply g1 p (.chooseMode 0)
    | _ => g1
  g2.stack.isEmpty && (namedPermanent g2 "Empowered Autogenerator").status.counterCount .charge == 1 &&
    (g2.player ⟨0⟩).manaPool.total == 1

#guard
  -- 5314: Centaur Vinecrasher in graveyard triggers when a land card is put into any graveyard!
  let g0 := addToGraveyard (addPermanent eocMain2 forest ⟨0⟩ ⟨0⟩) centaurVinecrasher ⟨0⟩
  let f0 := namedPermanent g0 "Forest"
  let g1 := (g0.sacrificeToGraveyard f0 "sac forest").receivePriority ⟨0⟩
  let g2 := Idle.settle g1 40
  -- Trigger resolves with optional pay {G}{G}; check it triggered and opened prompt (or resolved)
  let g0m := withGreenMana (addToGraveyard (addPermanent eocMain2 forest ⟨0⟩ ⟨0⟩) centaurVinecrasher ⟨0⟩) ⟨0⟩ 2
  let fm := namedPermanent g0m "Forest"
  let g1m := (g0m.sacrificeToGraveyard fm "sac forest").receivePriority ⟨0⟩
  let g2m := passBoth g1m
  let g3m := match g2m.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g2m p .accept) 40
    | _ => g2m
  let _ := g2
  inHand g3m ⟨0⟩ "Centaur Vinecrasher"

/-! ## 5322–5347 — Scouring Swarm, Solar Array, Lux Artillery, Gitrog, Braids, etc. -/

#guard
  -- 5334 & 5343: Lux Artillery + Solar Array sunburst instances stack on cast artifact creature!
  -- Spend {W} (via Solar Array) + {U} + {B} = 3 colors on a {3} artifact creature with Lux Artillery on board:
  -- 2 instances of sunburst → 3 + 3 = 6 +1/+1 counters!
  let artCrea : CardDef :=
    fromOracle ["Brass Golem", "{3}", "Artifact Creature — Golem", "1/1"]
  let g0 := addPermanent (addPermanent (addToHand eocMain2 artCrea ⟨0⟩) luxArtillery ⟨0⟩ ⟨0⟩) solarArray ⟨0⟩ ⟨0⟩
  let sa := namedPermanent g0 "Solar Array"
  -- Activate Solar Array's mana ability for {W}
  let g2 := mustApply g0 ⟨0⟩ (.activateManaAbility sa.id 0 #[.colored .white])
  -- Add {U} and {B} so 3 distinct colors are spent on Brass Golem
  let g3 := (g2.addMana ⟨0⟩ (.colored .blue) 1).addMana ⟨0⟩ (.colored .black) 1
  let bg := handCardNamed g3 ⟨0⟩ "Brass Golem"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast bg.id)) ⟨0⟩ .pay) 60
  onBattlefield g4 "Brass Golem" && (namedPermanent g4 "Brass Golem").status.plusOnePlusOne == 6

/-! ## 5349–5357 — Chrome Host Seedshark, Braids, Oracle of Mul Daya, Crystalline Crawler, Uurg, Korvold -/

#guard
  -- 5350: Braids, Arisen Nightmare sacrificing an artifact creature allows opponent to sacrifice
  -- either a noncreature artifact (Sol Ring) OR a creature (Grizzly Bears)!
  let artCrea : CardDef :=
    fromOracle ["Tin Man", "{2}", "Artifact Creature — Construct", "1/1"]
  let g0 := addPermanent (addPermanent (addPermanent eocMain2 braidsArisenNightmare ⟨0⟩ ⟨0⟩)
    artCrea ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .end 40
  let g2 := passBoth g1
  let tin := namedPermanent g2 "Tin Man"
  -- Player 0 accepts optional sacrifice and chooses Tin Man (artifact creature)
  let g2a := mustApply g2 ⟨0⟩ .accept
  let g3 := mustApply g2a ⟨0⟩ (.choosePermanents #[tin.id])
  -- Player 1 accepts optional sacrifice (Sol Ring is the sole matching permanent, so it is sacrificed immediately!)
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .accept) 40
  !onBattlefield g4 "Tin Man" && !onBattlefield g4 "Sol Ring" && life g4 ⟨1⟩ == 20

end Mtg.Engine.EocRulingTests.Part2

-- Merged from EocOracleTests3.lean
/-
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5358–5420`.
-/

namespace Mtg.Engine.EocRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 5358–5372 — Mayhem Devil, Korvold, Wastes, God-Eternal Bontu, Scouring Swarm, Juri, Long-Range Sensor, Lux Artillery, Moraug, Multani, Pentad Prism -/

#guard
  -- 5367: Lux Artillery end-step trigger requires ≥ 30 counters among artifacts and creatures you control
  -- (intervening-if: does not trigger at 29, triggers and deals 10 damage to each opponent at 30!)
  let g29 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b29 := namedPermanent g29 "Grizzly Bears"
  let g29 := g29.addCounters b29 .plusOnePlusOne 29
  let g29End := Idle.settle (skipTo g29 .end 40) 40
  let noTriggerAt29 := life g29End ⟨1⟩ == 20
  let g30 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b30 := namedPermanent g30 "Grizzly Bears"
  let g30 := g30.addCounters b30 .plusOnePlusOne 30
  let g30End := Idle.settle (skipTo g30 .end 40) 40
  let dealtTenAt30 := life g30End ⟨1⟩ == 10
  noTriggerAt29 && dealtTenAt30

#guard
  -- 5370: Moraug grants +1/+0 on the creature's very first attack (deals 3 combat damage for 2/2 Grizzly Bears)!
  let g0 := addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  let g2 := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers #[b1.id])) .postcombatMain 60
  life g2 ⟨1⟩ == 17

/-! ## 5373–5396 — Emry, Oracle of Mul Daya, Scouring Swarm, Steel Overseer, Sunburst, Swan Song, Szarel, Mycosynth Gardens, Uurg, Crystalline Crawler, Hearthhull, Gaze of Granite, Harrow, Patrolling Peacemaker, Formless Genesis, Uthros Research Craft, Moraug postcombat -/

#guard
  -- 5396: Moraug landfall twice during postcombat main phase → TWO consecutive extra combat phases
  -- (untapping creatures at the start of each!), followed directly by the end step (no extra main phase)!
  let g0 := addPermanent (addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) oracleOfMulDaya ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  -- Advance to postcombat main phase (skipping regular combat)
  let g1 := skipTo g0 .postcombatMain 60
  let mtn := handCardNamed g1 ⟨0⟩ "Mountain"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand mtn.id)) 40
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand fr.id)) 40
  -- First extra combat: Bears attacks (+1/+0 → 3 damage, opponent at 17)
  let g4 := skipToPending g3 .declareAttackers 40
  let b4 := namedPermanent g4 "Grizzly Bears"
  let g5 := mustApply g4 ⟨0⟩ (.declareAttackers #[b4.id])
  -- Second extra combat immediately follows: Bears untaps and attacks again (+2/+0 → 4 damage, opponent at 13)!
  let g6 := skipToPending g5 .declareAttackers 60
  let b6 := namedPermanent g6 "Grizzly Bears"
  let untappedForSecond := !b6.status.tapped
  let g7 := mustApply g6 ⟨0⟩ (.declareAttackers #[b6.id])
  -- After second extra combat ends, turn goes straight to `.end` (no postcombat main phase)!
  let g8 := skipTo g7 .end 60
  untappedForSecond && g8.step == .end && life g8 ⟨1⟩ == 13

/-! ## 5397–5420 — Etherium Sculptor, Multani, Emry, Deepglow Skate, Wastes, Eumidian Wastewaker, Formless Genesis, Oracle of Mul Daya, Golem Foundry, World Breaker, Myriad Landscape, Soul of Windgrace, Mayhem Devil, Mountain Valley, Loamcrafter Faun, Sprouting Goblin, Exploration Broodship, Evendo Brushrazer -/

#guard
  -- 5402 & 5410: Myriad Landscape can find 1 Wastes (basic land, no land type),
  -- rejects 2 Wastes (do not share a land type!), and accepts 2 Forests!
  let g0 := everyColor (addPermanent eocMain3 myriadLandscape ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 wastes ⟨0⟩) wastes ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let ml := namedPermanent g0 "Myriad Landscape"
  let idx := abIdx g0 ml "search your library"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate ml.id idx)) ⟨0⟩ .pay)
  let lib := (g1.player ⟨0⟩).library
  let wastesIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Wastes")
  let forestIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Forest")
  let rejectTwoWastes := isErr3 (g1.apply ⟨0⟩ (.choosePermanents (wastesIds.extract 0 2)))
  let gOneWaste := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (wastesIds.extract 0 1))) 40
  let okOneWaste := onBattlefield gOneWaste "Wastes"
  let gTwoForests := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (forestIds.extract 0 2))) 40
  let okTwoForests := (gTwoForests.battlefield.filter (fun o => gTwoForests.name o == "Forest")).size == 2
  rejectTwoWastes && okOneWaste && okTwoForests

#guard
  -- 5403 & 5420: Eumidian Wastewaker — player 0 discards a Forest card (counts!),
  -- defending player has empty hand so is forced to sacrifice a permanent (land token does NOT count as a land card!)
  let landTok : CardDef := { forest with name := "Forest Token", isToken := true }
  let g0 := addPermanent (addPermanent (addToHand eocMain3 forest ⟨0⟩) eumidianWastewaker ⟨0⟩ ⟨0⟩)
    landTok ⟨1⟩ ⟨1⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let ew := namedPermanent g1 "Eumidian Wastewaker"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ew.id])
  let g3 := passBoth g2
  -- Player 0 chooses to discard Forest from hand
  let frHand := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[frHand.id])
  -- Player 1 has empty hand → must sacrifice Forest Token
  let tok1 := namedPermanent g4 "Forest Token"
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[tok1.id])) 40
  -- Player 0 draws ONLY 1 card (for the Forest card, NOT for the Forest Token)!
  handSize g5 ⟨0⟩ == 1 && !onBattlefield g5 "Forest Token"

#guard
  -- 5414: Loamcrafter Faun — discarding 2 land cards queues reflexive trigger targeting up to 2
  -- nonland permanent cards in your graveyard and returns them to hand!
  let g0 := everyColor (addToHand (addToHand (addToHand eocMain3 loamcrafterFaun ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) solRing ⟨0⟩
  let lf := handCardNamed g0 ⟨0⟩ "Loamcrafter Faun"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lf.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  -- Discard both Forest and Mountain
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let mt := handCardNamed g2 ⟨0⟩ "Mountain"
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id, mt.id])
  -- Reflexive trigger asks for up to 2 target nonland permanent cards in graveyard
  let gbGy := namedGraveyardCard g3 ⟨0⟩ "Grizzly Bears"
  let srGy := namedGraveyardCard g3 ⟨0⟩ "Sol Ring"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.targets #[.card gbGy.id, .card srGy.id])) 40
  inHand g4 ⟨0⟩ "Grizzly Bears" && inHand g4 ⟨0⟩ "Sol Ring"

#guard
  -- 5418: Exploration Broodship (at 8+ charge counters) — once during each of your turns, cast a
  -- permanent spell from your graveyard by sacrificing a land as an additional cost (not active below 8
  -- counters, cannot cast instants/sorceries this way, and cannot cast a second permanent spell same turn).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eocMain3 explorationBroodship ⟨0⟩ ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) shock ⟨0⟩
  let eb0 := namedPermanent g0 "Exploration Broodship"
  let g7 := g0.addCounters eb0 .charge 7
  let cantCastAt7 := isErr3 (g7.apply ⟨0⟩ (.cast (namedGraveyardCard g7 ⟨0⟩ "Grizzly Bears").id))
  let g8 := g7.addCounters eb0 .charge 1
  let shGy := namedGraveyardCard g8 ⟨0⟩ "Shock"
  let gbGy := namedGraveyardCard g8 ⟨0⟩ "Grizzly Bears"
  let cantCastInstant := isErr3 (g8.apply ⟨0⟩ (.cast shGy.id))
  -- Cast Grizzly Bears from graveyard, sacrificing Forest
  let g1 := mustApply g8 ⟨0⟩ (.cast gbGy.id)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let fr := namedPermanent g2 "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 40
  let castFirst := onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Forest"
  -- Second graveyard permanent cast same turn is rejected!
  let hgGy := namedGraveyardCard g3 ⟨0⟩ "Hill Giant"
  let cantCastSecond := isErr3 (g3.apply ⟨0⟩ (.cast hgGy.id))
  cantCastAt7 && cantCastInstant && castFirst && cantCastSecond

#guard
  -- 5419: Evendo Brushrazer — sacrificing a nontoken permanent exiles top card of library,
  -- and lets you play that land card from exile during your main phase!
  let g0 := addToLibraryTop (addPermanent (addPermanent eocMain3 evendoBrushrazer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle ((g0.sacrificeToGraveyard gb "sac bears").receivePriority ⟨0⟩) 40
  let exiledLand? := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Forest")
  match exiledLand? with
  | none => false
  | some exLand =>
    let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exLand.id)) 40
    onBattlefield g2 "Forest"


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5295, "enters the battlefield attacking hasn't attacked that combat"),
  (5348, "additional combat phase will happen before your regular combat phase"),
  (5296, "phased-out token will phase in at the beginning of its controller's untap step"),
  (5306, "Choices made for permanents as they entered the battlefield are remembered"),
  (5297, "commit only one crime per spell or ability they control"),
  (5298, "targets at least one opponent, at least one permanent, spell, or ability an opponent controls"),
  (5305, "Changing the target or targets of a spell or ability won't affect"),
  (5310, "trigger at the same time as an ability that triggers whenever you commit a crime"),
  (5299, "Any \"enters\" abilities of the copied permanent will trigger"),
  (5308, "Except for also being an artifact, Phyrexian Metamorph copies exactly"),
  (5320, "copies a noncreature artifact, it is no longer a creature"),
  (5321, "You may choose only a permanent that's already on the battlefield"),
  (5344, "enters as whatever the chosen creature copied, except it's also an artifact"),
  (5345, "X is considered to be zero"),
  (5346, "Phyrexian Metamorph is not a token"),
  (5300, "may choose to sacrifice zero other permanents"),
  (5333, "put one into your graveyard before you can sacrifice anything"),
  (5335, "return that card to its owner's library first"),
  (5337, "won't be put onto the stack until after you've drawn cards"),
  (5339, "put it into the command zone before its ability puts it into your library"),
  (5340, "leaves the graveyard or exile while its last ability is on the stack"),
  (5342, "two or fewer cards in their library, the God is put on the bottom"),
  (5353, "you decide whether to put that card into its owner's library"),
  (5301, "must double each kind of counter on the permanents it targets"),
  (5302, "Because Wastes is a basic land"),
  (5303, "Casting the target card causes it to leave your graveyard and become a new object"),
  (5304, "Changeling is a characteristic-defining ability. It functions in all zones"),
  (5307, "Empowered Autogenerator's activated ability is a mana ability"),
  (5309, "use its power from when it was last on the battlefield"),
  (5311, "doesn't allow you to play lands on other players' turns"),
  (5312, "Horizon Explorer's last ability will trigger once for each player you attack"),
  (5313, "Baloth Prime leaves the battlefield at the same time as you sacrifice"),
  (5314, "Centaur Vinecrasher and a land card are put into your graveyard at the same time"),
  (5315, "doesn't count as \"crewing\" that Vehicle"),
  (5316, "base power and toughness will be set to 3/3"),
  (5317, "Effects that allow you to \"cast\" a card don't allow you to play a land card"),
  (5318, "Use the number of charge counters on it as it last existed on the battlefield"),
  (5319, "If Kilo is tapped to station a permanent, its last ability will resolve before"),
  (5322, "using Scouring Swarm's copiable values from when it was last on the battlefield"),
  (5323, "Soul of Windgrace enters the battlefield attacking, its first ability triggers only once"),
  (5324, "Surge Conductor's ability will trigger for each of those nontoken artifacts"),
  (5325, "Szarel leaves the battlefield at the same time as you sacrifice"),
  (5326, "use its power as it last existed on the battlefield to determine how many +1/+1 counters"),
  (5327, "If Tear Asunder is kicked, it can target any nonland permanent"),
  (5328, "Threefold Thunderhulk leaves the battlefield while its triggered ability is on the stack"),
  (5329, "always enters untapped if you control Horizon Explorer"),
  (5330, "value of that X is 0"),
  (5331, "Mayhem Devil's ability will resolve before that spell or ability"),
  (5332, "must get one of each kind of counter they already have"),
  (5334, "If a spell has multiple instances of sunburst, each one applies"),
  (5336, "Splendid Reclamation's effect puts that land onto the battlefield tapped"),
  (5338, "The Gitrog Monster's last ability triggers only once"),
  (5341, "put into its owner's graveyard as a state-based action before"),
  (5343, "each instance of sunburst works separately"),
  (5347, "The Mycosynth Gardens becomes a copy of whatever that artifact copied"),
  (5349, "use the value chosen for X when calculating that spell's mana value"),
  (5350, "each opponent may choose to sacrifice any permanent they control that shares any card type"),
  (5351, "new top card won't be revealed until you finish doing so"),
  (5352, "mana spent to pay those costs will count"),
  (5354, "If you control more than one Oracle of Mul Daya, the effects of their first abilities are cumulative"),
  (5355, "stays on top of your library"),
  (5356, "new top card is another land card, you can play that one too"),
  (5357, "If you sacrifice Korvold, its last ability triggers"),
  (5358, "If you sacrifice Mayhem Devil, its ability triggers"),
  (5359, "Korvold's last ability will resolve before that spell or ability"),
  (5360, "you can attack with Korvold. You won't sacrifice anything"),
  (5361, "Wastes must be in your card pool"),
  (5362, "exiled as you leave the game"),
  (5363, "will enter as a copy of whatever Scouring Swarm is copying"),
  (5364, "Juri's first ability doesn't allow you to sacrifice any permanents"),
  (5365, "Korvold's last ability is a triggered ability, not an activated ability"),
  (5366, "Long-Range Sensor's first ability will trigger once for each player you attack"),
  (5367, "check if there are thirty or more counters among artifacts and creatures you control"),
  (5368, "Mayhem Devil itself doesn't allow any player to sacrifice any permanents"),
  (5369, "counts times that creature attacked before Moraug was on the battlefield"),
  (5370, "The first time a creature attacks in a turn, the +1/+0 bonus will apply"),
  (5371, "In all other zones, it's a 0/0 creature card"),
  (5372, "Once Pentad Prism has run out of charge counters, it remains on the battlefield"),
  (5373, "opponents can't try to change by how much Emry's cost is reduced"),
  (5374, "Oracle of Mul Daya doesn't change the times when you can play a land card"),
  (5375, "counts the number of land cards in your graveyard as it resolves"),
  (5376, "including Steel Overseer"),
  (5377, "Sunburst checks what mana was actually spent to cast the spell"),
  (5378, "Sunburst checks what mana was actually spent to cast the spell"),
  (5379, "Swan Song can target a spell that can't be countered"),
  (5380, "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"),
  (5381, "doesn't change the times when you can play those land cards"),
  (5382, "copies exactly what was printed on the original artifact"),
  (5383, "works in all zones, not just on the battlefield"),
  (5384, "Colorless is not a color"),
  (5385, "reduces only the generic mana in Emry's cost"),
  (5386, "cumulative with similar effects"),
  (5387, "mana value of a creature token is 0"),
  (5388, "sacrifice of a land is part of the cost of casting Harrow"),
  (5389, "doesn't have to have resolved yet or at all"),
  (5390, "subtype Shapeshifter that appears on the type line"),
  (5391, "token copy will have Scouring Swarm's abilities"),
  (5392, "doesn't copy whether Scouring Swarm is tapped or untapped"),
  (5393, "resolves before the spell that caused it to trigger"),
  (5394, "do not count toward your normal one land you can play each turn"),
  (5395, "value of X is determined only once, as Formless Genesis resolves"),
  (5396, "There won't be an additional main phase after the additional combat phase"),
  (5397, "reduce only the generic portion of the artifact spell's total cost"),
  (5398, "doesn't change the mana cost or mana value of an artifact spell"),
  (5399, "Land cards in your graveyard can't be returned this way"),
  (5400, "mana value of the spell remains unchanged"),
  (5401, "put another counter on it for each counter it already has"),
  (5402, "Wastes is not a land type"),
  (5403, "If one of those players can't discard a card (such as by having no cards in hand), that player must sacrifice a permanent"),
  (5404, "You may use the retrace ability to cast it again"),
  (5405, "reveal each one before you draw it"),
  (5406, "Golem Foundry's first ability triggers and goes on the stack on top of it"),
  (5407, "activate the last ability only if World Breaker is in your graveyard"),
  (5408, "choose no targets if you don't want to double the counters"),
  (5409, "choose not to copy anything"),
  (5410, "choose to find one basic land card with Myriad Landscape's last ability"),
  (5411, "choose the land card as the triggered ability resolves"),
  (5412, "You control Mayhem Devil's triggered ability and choose the target"),
  (5413, "do not have to find a mountain or forest card"),
  (5414, "a second \"reflexive\" ability triggers when you discard one or more land cards this way"),
  (5415, "activate Soul of Windgrace's last ability even if it's already tapped"),
  (5416, "search for any land card with one of the basic land types, even if that land isn't a basic land"),
  (5417, "must follow the normal timing permissions and restrictions for the target artifact card"),
  (5418, "pay all costs and follow all timing rules for cards cast with the permission granted by Exploration Broodship"),
  (5419, "pay all costs and follow all timing rules for cards played with the permission granted by Evendo Brushrazer"),
  (5420, "Only count the cards that are land cards in the graveyard. If a player sacrifices a land token, you won't draw a card for it")
] == none

end Mtg.Engine.EocRulingTests.Part3

/-! ## Consolidated from `EosOracleTests.lean` -/

-- Merged from EosOracleTests.lean
/-!
# Edge of Eternities Bonus Sheet (EOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Bonus Sheet* (EOS)
is recorded in `uniqueOracleRulings`. Full EOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOS rulings live in `Mtg.Engine.EosOracleTests2`,
`Mtg.Engine.EosOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet`.
-/

namespace Mtg.Engine.EosRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8241
#guard uniqueEosOracleRulingCount == 73
#guard uniqueEosOracleRulings.all (fun r => (eosRuling r.id).id == r.id)
#guard uniqueEosOracleRulings.all (fun r => r.sets.any (· == "eos"))
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50

end Mtg.Engine.EosRulingTests.Part1

-- Merged from EosOracleTests2.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5421–5445` (plus shared EOS rulings `437`, `1272`, `1571`, `2064`, and
`5121`):
- **`Sunken Citadel`** (`5421`, `5470`): `"Land sources"` includes land
  permanents on the battlefield and land cards in hand/graveyard; two mana may
  be spent on one ability or split across two different abilities.
- **`Thespian's Stage`** (`5422`, `5449`, `5458`, `5466`): copies copiable
  values only (unanimated land, no counters), does not untap, skips ETB triggers
  and enters-with/as-enters replacements, loses `{T}: Add {C}`, and keeps its
  own `{2}, {T}` copy ability indefinitely.
- **`Meteor Crater`** (`5423`, `5460`): lands are colorless; cannot produce
  colorless mana; adds mana of any color among colored permanents you control.
- **`Mystifying Maze`** (`5424`, `5427`, `5464`): exiles an opponent's
  attacking creature (including one attacking a planeswalker or another player)
  and returns it tapped at the beginning of the next end step even if Mystifying
  Maze leaves the battlefield.
- **`Blast Zone`** (`5425`, `1272`, `5121`): `{X}{X}` requires paying `2 * X`;
  LKI charge counters after sacrificing itself destroy matching nonland
  permanents, with `{X}` in mana cost treated as 0 and non-copy tokens having
  mana value 0.
- **`Echoing Deeps`** (`5426`, `5430`, `5443`): declining enters untapped;
  copying a land card in a graveyard enters tapped as a copy of the printed land
  card with subtype `Cave` in addition, triggering copied ETB abilities and
  applying copied `"enters with"` / `"as enters"` replacements.
- **`Wandering Fumarole`** (`5428`, `5431`, `5432`, `5457`): Layer 7d P/T
  switching applies after all other P/T modifiers (such as `+2/+0`), switching
  twice restores original P/T, and nonlethal marked damage becomes lethal after
  switching.
- **`Blinkmoth Nexus`** (`5429`, `5442`, `1571`): summoning sickness prevents
  attacking and `{T}` abilities; can target itself with `+1/+1` once animated;
  activating after blocking does not remove it from combat.
- **`Contested War Zone`** (`5434`, `5446`, `5461`, `5465`): combat-damage
  control change does not tap or untap it, `"you"` follows its current
  controller, and `{1}, {T}` buffs all attacking creatures.
- **`Celestial Colonnade`** (`5435`, `5451`): tapping for mana after attacking
  does not remove it from combat, and tapping to pay an attack tax still lets it
  attack.
- **`Endless Sands`** (`5436`, `5445`, `2064`): linked exile returns exiled
  creature cards (not tokens or animated lands), and leaving and returning
  creates a new object with no access to previously exiled cards.
- **`Power Depot`** (`5437`, `5454`, `5463`, `5468`): enters with a `+1/+1`
  counter as a land, modular triggers on dying regardless of card types (and
  uses LKI `+1/+1` count when killed as a creature by minus-one/minus-one counters), cannot
  be cast as a spell, and its restricted mana cannot pay non-battlefield
  artifact card abilities.
- **`Gemstone Caverns`** (`5438`, `437`): non-starting-player pregame placement
  with a luck counter and hand exile; multiple copies survive pregame until
  Turn 1 upkeep SBA legend rule; produces `{C}` without a luck counter and any
  color with one.
- **`Inventors' Fair`** (`5444`, `5450`, `5467`): upkeep intervening-if checks
  three artifacts on trigger and resolution (allowing different artifacts).
-/

namespace Mtg.Engine.EosRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5421, 5470 — `Sunken Citadel` (land sources in any zone; splitting two mana) -/

#guard
  -- 5421 & 5470: Sunken Citadel chooses red as it enters tapped; tapping its second ability adds
  -- {R}{R} spendable on battlefield land abilities AND land cards in hand (cycling), split across
  -- two different abilities, and NOT spendable on a creature spell or creature ability!
  let cyclingLand : CardDef := fromOracle [
    "Cycle Dune",
    "Land",
    "{T}: Add {R}.",
    "Cycling {R}"
  ]
  let g0 := addToHand eosMain2 sunkenCitadel ⟨0⟩
  let scCard := handCardNamed g0 ⟨0⟩ "Sunken Citadel"
  let g1 := mustApply g0 ⟨0⟩ (.playLand scCard.id)
  -- Choose red as Sunken Citadel enters tapped
  let g2 :=
    match g1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .asEntersChooseColor .red) with
      | some rid => mustApply g1 ⟨0⟩ (.chooseReplacement rid)
      | none => g1
    | _ => g1
  let sc := namedPermanent g2 "Sunken Citadel"
  let enteredTappedRed := sc.status.tapped && sc.status.chosenColor == some .red
  let g3 := setTapped g2 sc.id false
  let g3 := addToHand (addPermanent g3 desertedTemple ⟨0⟩ ⟨0⟩) cyclingLand ⟨0⟩
  let g3 := addPermanent g3 mountain ⟨0⟩ ⟨0⟩
  let g3 := setTapped g3 (namedPermanent g3 "Mountain").id true
  -- Activate Sunken Citadel's second mana ability (index 1) -> {R}{R} for land sources
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility sc.id 1 #[.colored .red, .colored .red] #[])
  let pool := (g4.player ⟨0⟩).manaPool
  let cantPaySpell := !pool.canPay (ManaCost.ofColor .red) (ManaSpend.forSpell (types := #[.instant]))
  let cantPayCreatureAb := !pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceOnBattlefield := true))
  let canPayHandLand := pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.land]) (sourceOnBattlefield := false))
  -- Split the {R}{R}: spend {R} on Deserted Temple ({1}, {T}: Untap Mountain) and {R} on cycling Cycle Dune from hand!
  let dt := namedPermanent g4 "Deserted Temple"
  let mtn := namedPermanent g4 "Mountain"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.activate dt.id 1)) ⟨0⟩ (.target (.permanent mtn.id))) ⟨0⟩ .pay) 40
  let cyc := handCardNamed g5 ⟨0⟩ "Cycle Dune"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate cyc.id (abIdx g5 cyc "Draw a card"))) ⟨0⟩ .pay) 40
  let splitWorked := !(namedPermanent g6 "Mountain").status.tapped && inGraveyard g6 ⟨0⟩ "Cycle Dune"
  enteredTappedRed && cantPaySpell && cantPayCreatureAb && canPayHandLand && splitWorked

/-! ## 5422, 5449, 5458, 5466 — `Thespian's Stage` (copiable values, no ETB/counters, indefinite, stays tapped) -/

#guard
  -- 5422, 5458, 5466: Animate Celestial Colonnade into a 4/4 Elemental creature, then copy it with
  -- Thespian's Stage: Stage becomes an unanimated Celestial Colonnade (not a creature!), stays tapped,
  -- loses `{T}: Add {C}`, gains `{T}: Add {W} or {U}` & animate, and keeps `{2}, {T}` copy ability!
  let g0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) celestialColonnade ⟨0⟩ ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 10
  let col0 := namedPermanent g0 "Celestial Colonnade"
  let stg0 := namedPermanent g0 "Thespian's Stage"
  -- Animate Celestial Colonnade (index 1)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate col0.id 1)) ⟨0⟩ .pay) 40
  let colIsCreature := g1.isCreature (g1.object! col0.id)
  -- Activate Thespian's Stage (index 1) targeting animated Celestial Colonnade
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate stg0.id 1)) ⟨0⟩ (.target (.permanent col0.id))) ⟨0⟩ .pay) 40
  let stg2 := g2.object! stg0.id
  let notCreature := !g2.isCreature stg2
  let stillTapped := stg2.status.tapped
  let namedCol := g2.name stg2 == "Celestial Colonnade"
  let manaTypes := g2.intrinsicLandMana stg2
  let lostColorlessGainedWU := !manaTypes.contains .colorless && manaTypes.contains (.colored .white) && manaTypes.contains (.colored .blue)
  -- Keeps its own copy ability (3 activated abilities total: {T}: Add W/U, {3}{W}{U}: animate, {2}{T}: copy)
  let keptCopyAb := (g2.activatedAbilitiesOf stg2).size == 3
  -- 5449: Copying Blast Zone does NOT give Thespian's Stage a charge counter; copying Lotus Field does NOT trigger sacrifice!
  let gB0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) blastZone ⟨0⟩ ⟨0⟩
  let gB0 := addPermanent (everyColor gB0 ⟨0⟩ 6) lotusField ⟨0⟩ ⟨0⟩
  let stgB := namedPermanent gB0 "Thespian's Stage"
  let bzB := namedPermanent gB0 "Blast Zone"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.activate stgB.id 1)) ⟨0⟩ (.target (.permanent bzB.id))) ⟨0⟩ .pay) 40
  let noChargeCounter := (gB1.object! stgB.id).status.charge == 0
  let gB2 := setTapped gB1 stgB.id false
  let lfB := namedPermanent gB2 "Lotus Field"
  -- Re-copy Lotus Field using the preserved copy ability (last activated ability)
  let copyIdx := (gB2.activatedAbilitiesOf (gB2.object! stgB.id)).size - 1
  let gB3 := Idle.settle (mustApply (mustApply (mustApply gB2 ⟨0⟩ (.activate stgB.id copyIdx)) ⟨0⟩ (.target (.permanent lfB.id))) ⟨0⟩ .pay) 40
  let noEtbSacrifice := gB3.name (gB3.object! stgB.id) == "Lotus Field" && gB3.battlefield.size == 3
  colIsCreature && notCreature && stillTapped && namedCol && lostColorlessGainedWU && keptCopyAb && noChargeCounter && noEtbSacrifice

/-! ## 5423, 5460 — `Meteor Crater` (lands are colorless; can't produce colorless; colored permanent colors) -/

#guard
  -- 5423 & 5460: With only lands (colorless), Meteor Crater produces NO mana and cannot add {C}.
  -- With Grizzly Bears (green), Meteor Crater produces {G} (and still cannot produce {C} or {U}).
  let g0 := addPermanent (addPermanent eosMain2 meteorCrater ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent g0 "Meteor Crater"
  let noneWithOnlyLands := (g0.intrinsicLandMana mc0).isEmpty &&
    isErrEos2 (g0.apply ⟨0⟩ (.tapForMana mc0.id .colorless))
  let g1 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let mc1 := namedPermanent g1 "Meteor Crater"
  let onlyGreen := g1.intrinsicLandMana mc1 == #[.colored .green] &&
    isErrEos2 (g1.apply ⟨0⟩ (.tapForMana mc1.id .colorless))
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana mc1.id (.colored .green))
  let addedGreen := (g2.player ⟨0⟩).manaPool.get (.colored .green) == 1
  noneWithOnlyLands && onlyGreen && addedGreen

/-! ## 5424, 5427, 5464 — `Mystifying Maze` (attacking opponent's creature; returns even if Maze leaves) -/

#guard
  -- 5427: Opponent attacks with Grizzly Bears; Player 0 exiles it with Mystifying Maze, then
  -- Strip Mine destroys Mystifying Maze before the end step; Grizzly Bears still returns tapped at end step!
  let g0 := addPermanent (addPermanent (addPermanent eosMain2 mystifyingMaze ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) stripMine ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears1.id])
  -- Pass priority from Player 0 to Player 1 in declare attackers step, then supply mana for Mystifying Maze
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 6
  let maze := namedPermanent g3 "Mystifying Maze"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.activate maze.id 1)) ⟨1⟩ (.target (.permanent bears1.id))) ⟨1⟩ .pay) 40
  let exiledNow := !onBattlefield g4 "Grizzly Bears" && inExile g4 "Grizzly Bears"
  -- Player 0 sacrifices Strip Mine to destroy Mystifying Maze before the end step!
  let sm := namedPermanent g4 "Strip Mine"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent maze.id))) 40
  let mazeGone := !onBattlefield g5 "Mystifying Maze"
  -- Advance to end step and settle delayed return trigger!
  let g6 := Idle.settle (skipTo g5 .end 60) 40
  let returnedTapped := onBattlefield g6 "Grizzly Bears" && (namedPermanent g6 "Grizzly Bears").status.tapped
  exiledNow && mazeGone && returnedTapped

/-! ## 5425, 1272, 5121 — `Blast Zone` (`{X}{X}` = `2*X`; LKI charge counters; MV 0 for `{X}` & tokens) -/

#guard
  -- 5425: Blast Zone enters with 1 charge counter. Activating `{X}{X}, {T}` with X = 1 costs {2}
  -- (not {1}!), putting 1 charge counter on Blast Zone (total 2). Sacrificing Blast Zone destroys
  -- Grizzly Bears (MV 2) while leaving Hill Giant (MV 4), a 0-MV token, and Lands untouched!
  let g0 := addToHand eosMain2 blastZone ⟨0⟩
  let bzCard := handCardNamed g0 ⟨0⟩ "Blast Zone"
  let g1 := mustApply g0 ⟨0⟩ (.playLand bzCard.id)
  let bz1 := namedPermanent g1 "Blast Zone"
  let enteredWith1 := bz1.status.charge == 1
  -- With only {1} mana, choosing X = 1 for {X}{X} reverses (cannot pay {2})!
  let gOnly1 := withRedMana g1 ⟨0⟩ 1
  let gProp1 := mustApply (mustApply gOnly1 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)
  let cantPaySingle :=
    match gProp1.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.log.any (fun s => mentions s "reversed") && gRev.stack.isEmpty
  -- With {2} mana, X = 1 pays {2} and puts 1 charge counter (total 2)
  let g2 := withRedMana g1 ⟨0⟩ 2
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  let nowTwo := (namedPermanent g3 "Blast Zone").status.charge == 2
  -- Add targets: Grizzly Bears (MV 2), Hill Giant (MV 4), 1/1 token (MV 0), Mountain (Land)
  let tokDef : CardDef := { grizzlyBears with name := "Zero Token", manaCost := ManaCost.empty, isToken := true }
  let g4 := addPermanent (addPermanent (addPermanent (addPermanent g3 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) tokDef ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let bz4 := namedPermanent g4 "Blast Zone"
  let g4 := withRedMana (setTapped g4 bz4.id false) ⟨0⟩ 3
  -- Activate `{3}, {T}, Sacrifice Blast Zone`: uses LKI charge count = 2!
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate bz4.id 2)) ⟨0⟩ .pay) 40
  let destroyedMV2Only := !onBattlefield g5 "Grizzly Bears" &&
    onBattlefield g5 "Hill Giant" && onBattlefield g5 "Zero Token" && onBattlefield g5 "Mountain"
  enteredWith1 && cantPaySingle && nowTwo && destroyedMV2Only

/-! ## 5426, 5430, 5443 — `Echoing Deeps` (decline enters untapped; copy GY land tapped + Cave + ETB/counters) -/

#guard
  -- 5443: Declining to copy a graveyard land lets Echoing Deeps enter UNTAPPED!
  let gDecl0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edDecl := handCardNamed gDecl0 ⟨0⟩ "Echoing Deeps"
  let gDecl1 := mustApply gDecl0 ⟨0⟩ (.playLand edDecl.id)
  let gDecl2 :=
    match gDecl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .declineEntersAsCopy) with
      | some rid => mustApply gDecl1 ⟨0⟩ (.chooseReplacement rid)
      | none => gDecl1
    | _ => gDecl1
  let declinedUntapped := onBattlefield gDecl2 "Echoing Deeps" &&
    !(namedPermanent gDecl2 "Echoing Deeps").status.tapped
  -- 5426 & 5430: Copying Blast Zone in opponent's graveyard enters TAPPED, as a Cave, WITH a charge counter!
  let gCopy0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edCopy := handCardNamed gCopy0 ⟨0⟩ "Echoing Deeps"
  let gCopy1 := mustApply gCopy0 ⟨0⟩ (.playLand edCopy.id)
  let gCopy2 :=
    match gCopy1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gCopy1 ⟨0⟩ (.chooseReplacement rid)
      | none => gCopy1
    | _ => gCopy1
  let bzCopy := namedPermanent gCopy2 "Blast Zone"
  let copiedTappedCaveCounter := bzCopy.status.tapped &&
    gCopy2.hasSubtype bzCopy .cave && bzCopy.status.charge == 1
  -- 5426: Copying Lotus Field in graveyard triggers its ETB "sacrifice two lands" ability!
  let gLf0 := addPermanent (addPermanent (addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) lotusField ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let edLf := handCardNamed gLf0 ⟨0⟩ "Echoing Deeps"
  let gLf1 := mustApply gLf0 ⟨0⟩ (.playLand edLf.id)
  let gLf2 :=
    match gLf1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gLf1 ⟨0⟩ (.chooseReplacement rid)
      | none => gLf1
    | _ => gLf1
  let lfTriggered := gLf2.stack.size == 1 && onBattlefield gLf2 "Lotus Field" &&
    gLf2.hasSubtype (namedPermanent gLf2 "Lotus Field") .cave
  declinedUntapped && copiedTappedCaveCounter && lfTriggered

/-! ## 5428, 5431, 5432, 5457 — `Wandering Fumarole` (Layer 7d P/T switch, double switch, lethal damage) -/

#guard
  -- 5431, 5457, 5428: Animate Wandering Fumarole (1/4), switch P/T -> 4/1, then apply +2/+0 -> 4/3
  -- (Layer 7c before 7d!), switch again -> 3/4, and verify 2 damage dealt while 1/4 becomes lethal after switch to 4/1!
  let g0 := everyColor (addPermanent eosMain2 wanderingFumarole ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let wf0 := namedPermanent g0 "Wandering Fumarole"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate wf0.id 1)) ⟨0⟩ .pay) 40
  let is14 := g1.power (g1.object! wf0.id) == 1 && g1.toughness (g1.object! wf0.id) == 4
  -- Activate granted "{0}: Switch power and toughness" (ability index 2)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate wf0.id 2)) 40
  let is41 := g2.power (g2.object! wf0.id) == 4 && g2.toughness (g2.object! wf0.id) == 1
  -- Give +2/+0 after switching -> Layer 7c makes it 3/4, then Layer 7d switches to 4/3!
  let g3 := g2.createEffect (.pump wf0.id 2 0)
  let is43 := g3.power (g3.object! wf0.id) == 4 && g3.toughness (g3.object! wf0.id) == 3
  -- Switch a second time -> back to 3/4!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.activate wf0.id 2)) 40
  let is34 := g4.power (g4.object! wf0.id) == 3 && g4.toughness (g4.object! wf0.id) == 4
  -- 5428: Shock (2 damage) on 1/4 Wandering Fumarole is nonlethal; switching P/T to 4/1 makes it lethal!
  let gD0 := everyColor (addToHand g1 shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed gD0 ⟨0⟩ "Shock"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ sh.id (.permanent wf0.id)) ⟨0⟩ .pay) 40
  let survivedAt14 := onBattlefield gD1 "Wandering Fumarole"
  let gD2 := Idle.settle (mustApply gD1 ⟨0⟩ (.activate wf0.id 2)) 40
  let diedAfterSwitch := !onBattlefield gD2 "Wandering Fumarole" && inGraveyard gD2 ⟨0⟩ "Wandering Fumarole"
  is14 && is41 && is43 && is34 && survivedAt14 && diedAfterSwitch

/-! ## 5429, 5442, 1571 — `Blinkmoth Nexus` & animated creature-land summoning sickness -/

#guard
  -- 5442 & 1571: Playing Blinkmoth Nexus this turn and animating it gives it summoning sickness
  -- (cannot tap for mana or attack this turn).
  let gS0 := everyColor (addToHand eosMain2 blinkmothNexus ⟨0⟩) ⟨0⟩ 4
  let bnCard := handCardNamed gS0 ⟨0⟩ "Blinkmoth Nexus"
  let gS1 := mustApply gS0 ⟨0⟩ (.playLand bnCard.id)
  let bn1 := namedPermanent gS1 "Blinkmoth Nexus"
  let gS2 := Idle.settle (mustApply (mustApply gS1 ⟨0⟩ (.activate bn1.id 1)) ⟨0⟩ .pay) 40
  let cantTapSick := isErrEos2 (gS2.apply ⟨0⟩ (.tapForMana bn1.id .colorless))
  let gSAtk := skipToPending gS2 .declareAttackers 40
  let cantAttackSick := isErrEos2 (gSAtk.apply ⟨0⟩ (.declareAttackers #[bn1.id]))
  -- 5429: On a later turn (not summoning sick), Blinkmoth Nexus can animate, block Grizzly Bears,
  -- then tap itself to give itself +1/+1 (becoming 2/2) and stay in combat to trade with 2/2 Bears!
  let gC0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) blinkmothNexus ⟨1⟩ ⟨1⟩)
  let gC1 := skipToPending gC0 .declareAttackers 40
  let bears := namedPermanent gC1 "Grizzly Bears"
  let gC2 := mustApply gC1 ⟨0⟩ (.declareAttackers #[bears.id])
  let gC3 := everyColor (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 4
  let bnC := namedPermanent gC3 "Blinkmoth Nexus"
  -- Player 1 animates Blinkmoth Nexus into a 1/1 Blinkmoth artifact creature with flying
  let gC4 := Idle.settle (mustApply (mustApply gC3 ⟨1⟩ (.activate bnC.id 1)) ⟨1⟩ .pay) 40
  let gC5 := skipToPending gC4 .declareBlockers 40
  -- Player 1 blocks Grizzly Bears with Blinkmoth Nexus
  let gC6 := mustApply gC5 ⟨1⟩ (.declareBlockers #[(bnC.id, bears.id)])
  -- Player 0 passes in declare blockers; Player 1 activates Blinkmoth Nexus's last ability targeting itself!
  let gC7 := everyColor (mustApply gC6 ⟨0⟩ .pass) ⟨1⟩ 4
  let gC8 := Idle.settle (mustApply (mustApply (mustApply gC7 ⟨1⟩ (.activate bnC.id 2)) ⟨1⟩ (.target (.permanent bnC.id))) ⟨1⟩ .pay) 40
  let buffed22 := gC8.power (gC8.object! bnC.id) == 2 && gC8.toughness (gC8.object! bnC.id) == 2
  -- Proceed through combat damage: both 2/2 Bears and 2/2 Blinkmoth Nexus die (Nexus was NOT removed from combat!)
  let gC9 := skipTo gC8 .postcombatMain 60
  let tradedInCombat := !onBattlefield gC9 "Grizzly Bears" && !onBattlefield gC9 "Blinkmoth Nexus" && life gC9 ⟨1⟩ == 20
  cantTapSick && cantAttackSick && buffed22 && tradedInCombat

/-! ## 5434, 5435, 5451 — `Contested War Zone` & `Celestial Colonnade` -/

#guard
  -- 5434: Contested War Zone starts tapped under Player 1; Player 0's Grizzly Bears deals combat
  -- damage to Player 1 -> Player 0 gains control of Contested War Zone and it remains tapped!
  let gW0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let wz0 := namedPermanent gW0 "Contested War Zone"
  let gW0 := gW0.becomeTapped wz0
  let gW1 := skipToPending gW0 .declareAttackers 40
  let bears := namedPermanent gW1 "Grizzly Bears"
  let gW2 := skipTo (mustApply gW1 ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  let wz2 := namedPermanent gW2 "Contested War Zone"
  let stolenStillTapped := gW2.controllerOf wz2 == some ⟨0⟩ && wz2.status.tapped
  -- 5451: Celestial Colonnade (vigilance) attacks untapped, then taps for {W} during combat and still deals 4 damage!
  let gCol0 := readyCreaturesEos2 (everyColor (addPermanent eosMain2 celestialColonnade ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  let col := namedPermanent gCol0 "Celestial Colonnade"
  let gCol1 := Idle.settle (mustApply (mustApply gCol0 ⟨0⟩ (.activate col.id 1)) ⟨0⟩ .pay) 40
  let gCol2 := skipToPending gCol1 .declareAttackers 40
  let gCol3 := mustApply gCol2 ⟨0⟩ (.declareAttackers #[col.id])
  let untappedAttacking := !(gCol3.object! col.id).status.tapped
  let gCol4 := mustApply gCol3 ⟨0⟩ (.tapForMana col.id (.colored .white))
  let gCol5 := skipTo gCol4 .postcombatMain 60
  let stillDealt4 := life gCol5 ⟨1⟩ == 16
  stolenStillTapped && untappedAttacking && stillDealt4

/-! ## 5436, 5445, 2064 — `Endless Sands` (linked exile, leaving resets link, non-creature cards don't return) -/

#guard
  -- 5445: Exile both Grizzly Bears (creature card) and an animated Mutavault (land card, not a creature card
  -- in exile) with Endless Sands. Sacrificing Endless Sands returns Grizzly Bears and leaves Mutavault in exile!
  let g0 := readyCreaturesEos2 (everyColor (addPermanent (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mutavault ⟨0⟩ ⟨0⟩) ⟨0⟩ 10)
  let es := namedPermanent g0 "Endless Sands"
  let bears := namedPermanent g0 "Grizzly Bears"
  let mv := namedPermanent g0 "Mutavault"
  -- Exile Grizzly Bears with Endless Sands
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  -- Untap Endless Sands, animate Mutavault, exile Mutavault with Endless Sands
  let g2 := setTapped g1 es.id false
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate mv.id 1)) ⟨0⟩ .pay) 40
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent mv.id))) ⟨0⟩ .pay) 40
  -- Untap and activate Endless Sands's last ability ({4}, {T}, Sacrifice)
  let g5 := setTapped g4 es.id false
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate es.id 2)) ⟨0⟩ .pay) 40
  let returnedBearsOnly := onBattlefield g6 "Grizzly Bears" && !onBattlefield g6 "Mutavault" && inExile g6 "Mutavault"
  -- 5436: If Endless Sands leaves and returns as a new object, sacrificing the new object does NOT return old exiled cards!
  let gL0 := everyColor (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let esL := namedPermanent gL0 "Endless Sands"
  let bearsL := namedPermanent gL0 "Grizzly Bears"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.activate esL.id 1)) ⟨0⟩ (.target (.permanent bearsL.id))) ⟨0⟩ .pay) 40
  -- Bounce Endless Sands to hand and replay it (new object!)
  let (gL2, esHandId) := gL1.move esL.id (.hand ⟨0⟩)
  let gL3 := mustApply gL2 ⟨0⟩ (.playLand esHandId)
  let esNew := namedPermanent gL3 "Endless Sands"
  let gL4 := Idle.settle (mustApply (mustApply gL3 ⟨0⟩ (.activate esNew.id 2)) ⟨0⟩ .pay) 40
  let lostInDunes := !onBattlefield gL4 "Grizzly Bears" && inExile gL4 "Grizzly Bears"
  returnedBearsOnly && lostInDunes

/-! ## 5437, 5454, 5463, 5468 — `Power Depot` (Artifact Land, Modular 1, LKI minus-one/minus-one, restricted mana) -/

#guard
  -- 5454 & 5468: Power Depot cannot be cast as a spell; played as a land it enters tapped with a +1/+1
  -- counter (Modular 1); when destroyed as a noncreature Artifact Land, Modular triggers and moves its +1/+1
  -- counter onto target artifact creature!
  let artBot : CardDef := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let g0 := addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩
  let pdCard := handCardNamed g0 ⟨0⟩ "Power Depot"
  let cantCast := isErrEos2 (g0.apply ⟨0⟩ (.cast pdCard.id))
  let g1 := mustApply g0 ⟨0⟩ (.playLand pdCard.id)
  let pd1 := namedPermanent g1 "Power Depot"
  let enteredWithCounter := pd1.status.tapped && pd1.status.plusOnePlusOne == 1
  -- 5463: Power Depot's second mana ability pays for artifact spells and battlefield artifact abilities,
  -- NOT artifact cards in hand/graveyard (e.g. cycling/unearth)!
  let g2 := setTapped g1 pd1.id false
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility pd1.id 1 #[.colored .blue] #[])
  let pool := (g3.player ⟨0⟩).manaPool
  let manaRestrictionOk :=
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.artifact])) &&
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := true)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := false)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.creature]))
  -- Destroy Power Depot with Strip Mine -> Modular trigger targets Test Bot and puts 1 +1/+1 counter on it!
  let g4 := addPermanent g3 stripMine ⟨0⟩ ⟨0⟩
  let sm := namedPermanent g4 "Strip Mine"
  let bot := namedPermanent g4 "Test Bot"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent pd1.id))
  let g6 := passBoth g5
  -- Modular trigger asks for target artifact creature (Test Bot), then optional accept!
  let g7 := passBoth (mustApply g6 ⟨0⟩ (.target (.permanent bot.id)))
  let g8 := Idle.settle (mustApply g7 ⟨0⟩ .accept) 40
  let modularMovedCounter := (namedPermanent g8 "Test Bot").status.plusOnePlusOne == 1
  -- 5437: If animated Power Depot (with a +1/+1 counter) dies to lethal -1/-1 counters simultaneously
  -- via SBA, LKI still sees its +1/+1 counter and Modular moves 1 +1/+1 counter onto Test Bot!
  let animLand : CardDef := fromOracle [
    "Animate Land Test",
    "{G}",
    "Instant",
    "Target land becomes a 1/1 creature until end of turn. It's still a land."
  ]
  let putNegTwo : CardDef := fromOracle [
    "Wither Touch",
    "{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]
  let gN0 := everyColor (addToHand (addToHand (addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩) animLand ⟨0⟩) putNegTwo ⟨0⟩) ⟨0⟩ 4
  let pdNCard := handCardNamed gN0 ⟨0⟩ "Power Depot"
  let gN1 := mustApply gN0 ⟨0⟩ (.playLand pdNCard.id)
  let pdN := namedPermanent gN1 "Power Depot"
  let botN := namedPermanent gN1 "Test Bot"
  let animCard := handCardNamed gN1 ⟨0⟩ "Animate Land Test"
  let gN2 := Idle.settle (mustApply (proposeTargeted gN1 ⟨0⟩ animCard.id (.permanent pdN.id)) ⟨0⟩ .pay) 40
  let negCard := handCardNamed gN2 ⟨0⟩ "Wither Touch"
  -- Put two -1/-1 counters on 2/2 (1/1 + 1 +1/+1 counter) Power Depot -> toughness 0 & counter cancellation simultaneously!
  let gN3 := passBoth (mustApply (proposeTargeted gN2 ⟨0⟩ negCard.id (.permanent pdN.id)) ⟨0⟩ .pay)
  let gN4 := passBoth (mustApply gN3 ⟨0⟩ (.target (.permanent botN.id)))
  let gN5 := Idle.settle (mustApply gN4 ⟨0⟩ .accept) 40
  let lkiModularWorked := !onBattlefield gN5 "Power Depot" && (namedPermanent gN5 "Test Bot").status.plusOnePlusOne == 1
  cantCast && enteredWithCounter && manaRestrictionOk && modularMovedCounter && lkiModularWorked

/-! ## 5438, 437 — `Gemstone Caverns` (non-starting player pregame, luck counter + hand exile, legend rule at Turn 1 upkeep) -/

#guard
  -- 437 & 5438: Player 0 (starting player) with Gemstone Caverns in hand gets NO pregame offer.
  -- Player 1 (non-starting player) with TWO Gemstone Caverns and two Forests in hand puts BOTH
  -- Gemstone Caverns onto the battlefield with luck counters, exiling two cards from hand;
  -- when Turn 1 begins, SBA legend rule puts one Gemstone Caverns into Player 1's graveyard
  -- before Player 0 gets priority in the upkeep step!
  let g0 := emptyHand (emptyHand afterDraw ⟨0⟩) ⟨1⟩
  let g0 := addToHand g0 gemstoneCaverns ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 gemstoneCaverns ⟨1⟩) gemstoneCaverns ⟨1⟩) forest ⟨1⟩) mountain ⟨1⟩
  let g0 := g0.change (.awaitingOpeningBegin true)
  let g1 := g0.applyOpeningHandActions
  -- Starting player (0) was skipped; prompt is for Player 1!
  let p1PromptedFirst :=
    match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.beginOnBattlefield ids) _ _) => ids.size == 2
    | _ => false
  -- Player 1 accepts first Gemstone Caverns, then exiles Forest from hand
  let g2 := mustApply g1 ⟨1⟩ .accept
  let forestId := (handCardNamed g2 ⟨1⟩ "Forest").id
  let g3 := mustApply g2 ⟨1⟩ (.choosePermanents #[forestId])
  -- Player 1 accepts second Gemstone Caverns, then exiles Mountain from hand
  let g4 := mustApply g3 ⟨1⟩ .accept
  let mtnId := (handCardNamed g4 ⟨1⟩ "Mountain").id
  let g5 := mustApply g4 ⟨1⟩ (.choosePermanents #[mtnId])
  -- Both entered during pregame, then Turn 1 began and legend-rule SBA prompted Player 1 to choose which to keep!
  let bothExiled := inExile g5 "Forest" && inExile g5 "Mountain"
  let legendRuleAtUpkeep :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids => ids.size == 2
    | _ => false
  let g6 :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids =>
      match ids[0]? with
      | some keepId => mustApply g5 ⟨1⟩ (.keepLegend keepId)
      | none => g5
    | _ => g5
  let oneCavernsWithLuck :=
    (g6.battlefield.filter (fun o => o.name == "Gemstone Caverns")).size == 1 &&
    inGraveyard g6 ⟨1⟩ "Gemstone Caverns" &&
    (namedPermanent g6 "Gemstone Caverns").status.luck == 1
  -- Conditional mana + Reflecting Pool: with luck counter -> any color (not {C}); without -> {C} only!
  let gM0 := addPermanent (addPermanent eosMain2 gemstoneCaverns ⟨0⟩ ⟨0⟩) reflectingPool ⟨0⟩ ⟨0⟩
  let gc0 := namedPermanent gM0 "Gemstone Caverns"
  let rp0 := namedPermanent gM0 "Reflecting Pool"
  let rp0Out := (gM0.manaAbilityDefs rp0)[0]!.output.producibleTypes
  let noLuckOnlyC := gM0.intrinsicLandMana gc0 == #[.colorless] &&
    rp0Out == #[.colorless] &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 1 &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 0
  let gM1 := gM0.addCounters gc0 .luck 1
  let gc1 := namedPermanent gM1 "Gemstone Caverns"
  let rp1 := namedPermanent gM1 "Reflecting Pool"
  let rp1Out := (gM1.manaAbilityDefs rp1)[0]!.output.producibleTypes
  let withLuckAnyColor := !(gM1.intrinsicLandMana gc1).contains .colorless &&
    (gM1.intrinsicLandMana gc1).size == 5 &&
    rp1Out.size == 5 && !rp1Out.contains .colorless &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 0
  let gM2 := mustApply gM1 ⟨0⟩ (.tapForMana gc1.id (.colored .blue))
  let tappedForBlue := (gM2.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  p1PromptedFirst && bothExiled && legendRuleAtUpkeep && oneCavernsWithLuck &&
    noLuckOnlyC && withLuckAnyColor && tappedForBlue

/-! ## 5444, 5450, 5467, 1451 — `Inventors' Fair` (upkeep intervening-if & activation check) -/

#guard
  -- 5450 & 5444: With 2 artifacts, Inventors' Fair does not trigger at upkeep.
  -- With 3 artifacts, it triggers and gains 1 life!
  let art1 : CardDef := fromOracle ["Tiny Rock A", "{1}", "Artifact"]
  let art2 : CardDef := fromOracle ["Tiny Rock B", "{1}", "Artifact"]
  let art3 : CardDef := fromOracle ["Tiny Rock C", "{1}", "Artifact"]
  let gTwo := addPermanent (addPermanent (addPermanent eosMain2 inventorsFair ⟨0⟩ ⟨0⟩) art1 ⟨0⟩ ⟨0⟩) art2 ⟨0⟩ ⟨0⟩
  let gTwoNext :=
    let g1 := skipTo (passBoth gTwo) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let noGainAt2 := life gTwoNext ⟨0⟩ == 20
  let gThree := addPermanent gTwo art3 ⟨0⟩ ⟨0⟩
  -- Advance to Player 0's next upkeep and resolve
  let gThreeNext :=
    let g1 := skipTo (passBoth gThree) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let gainedAt3 := life gThreeNext ⟨0⟩ == 21
  -- 5467: Tutor activation checks 3 artifacts only on activation (losing one in response still resolves)!
  let smashArt : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let gAct0 := addToHand (addToLibraryTop (everyColor gThree ⟨0⟩ 8) art1 ⟨0⟩) smashArt ⟨0⟩
  let fair := namedPermanent gAct0 "Inventors' Fair"
  let rockA := namedPermanent gAct0 "Tiny Rock A"
  let gAct1 := mustApply (mustApply gAct0 ⟨0⟩ (.activate fair.id 1)) ⟨0⟩ .pay
  -- Respond by destroying one artifact so Player 0 controls only 2 artifacts when tutor resolves!
  let shCard := handCardNamed gAct1 ⟨0⟩ "Test Shatter"
  let gAct1b := passBoth (mustApply (proposeTargeted gAct1 ⟨0⟩ shCard.id (.permanent rockA.id)) ⟨0⟩ .pay)
  let onlyTwoLeft := (gAct1b.permanentsOf ⟨0⟩ |>.filter gAct1b.isArtifact).size == 2
  let gAct2 := passBoth gAct1b
  let foundId := ((gAct2.player ⟨0⟩).library.filter fun id => (gAct2.object! id).name == "Tiny Rock A")[0]!
  let gAct3 := Idle.settle (mustApply gAct2 ⟨0⟩ (.choosePermanents #[foundId])) 40
  let tutoredArtifact := onlyTwoLeft && inHand gAct3 ⟨0⟩ "Tiny Rock A"
  noGainAt2 && gainedAt3 && tutoredArtifact

end Mtg.Engine.EosRulingTests.Part2

-- Merged from EosOracleTests3.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5433`, `5439–5441`, `5446–5448`, `5452–5453`, `5455–5456`, `5459`,
`5461–5462`, `5465`, and `5469` (plus shared EOS rulings `784`, `844`,
`957–961`, `1286`, `2845–2846`, `3826`, `4516–4519`, and `4537–4538`):
- **`Mirrorpool`** (`5433`, `5439`, `5440`, `5441`, `5447`, `5459`, `5469`,
  `784`, `844`, `1286`): copying untargeted/targeted instants & sorceries on the
  stack without casting them, retargeting copies, copying creature copiable
  values only (ignoring counters/tapped/buffs, preserving copy-of-copy, triggering
  ETB).
- **`Contested War Zone`** (`5446`, `5461`, `5465`): `{1}, {T}` buffs all
  attacking creatures including opponents', and `"you"` tracks the current
  controller.
- **`Shambling Vent`** (`5448`): activating twice grants redundant lifelink
  (only gains damage once).
- **`Bonders' Enclave`** (`5452`, `5453`): activation checks creature with
  power 4+ only on activation, not on resolution (removing the 4-power creature
  in response still draws a card!).
- **`Terrain Generator`** (`5455`, `5456`): putting a basic land onto the
  battlefield tapped is optional and does not consume your land play for the turn.
- **`Eldrazi Temple`** (`5462`): `{C}{C}` pays for colorless Eldrazi spells and
  activated abilities of battlefield colorless Eldrazi, NOT colored Eldrazi or
  Eldrazi cards in hand/graveyard.
- **Shared EOS reprint rulings**: `Reflecting Pool` (`957–961` including
  `Power Depot` and `Plaza of Heroes`), `Scavenger Grounds` (`2845–2846`),
  `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), and `Raging Ravine`
  (`4537–4538`).
-/

namespace Mtg.Engine.EosRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5433, 5439, 5440, 5441, 5447, 5459, 5469, 784, 844, 1286 — `Mirrorpool` -/

#guard
  -- 5447 & 5459: Mirrorpool copies an untargeted instant ("Draw a card.") on the stack without
  -- triggering a cast watcher; Player 0 draws 2 cards total (original + copy) and cast watcher fires once!
  let castWatcher : CardDef := fromOracle [
    "Spell Watcher", "{1}{U}", "Creature — Wizard", "1/1",
    "Whenever you cast an instant or sorcery spell, you gain 1 life."
  ]
  let cantrip : CardDef := fromOracle ["Simple Draw", "{U}", "Instant", "Draw a card."]
  let g0 := addPermanent (addPermanent (addToHand eosMain3 cantrip ⟨0⟩) mirrorpool ⟨0⟩ ⟨0⟩) castWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (withMana (everyColor g0 ⟨0⟩ 4) ⟨0⟩ .blue 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Add {C} mana for Mirrorpool's {2}{C} cost
  let g0 := g0.addMana ⟨0⟩ .colorless 2
  let mp := namedPermanent g0 "Mirrorpool"
  let dr := handCardNamed g0 ⟨0⟩ "Simple Draw"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  -- Activate Mirrorpool's spell-copy ability (index 1) targeting Simple Draw on the stack
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate mp.id 1)) ⟨0⟩ (.target (.card spellId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let drewTwoCastOnce := handSize g3 ⟨0⟩ == 2 && life g3 ⟨0⟩ == 21
  -- 5433 & 784: Mirrorpool copies a tapped, buffed ETB creature with +1/+1 counters -> token enters
  -- untapped with 0 counters, base P/T, and triggers the copied creature's ETB ability!
  let etbBear : CardDef := fromOracle [
    "Life Bear", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (addPermanent eosMain3 mirrorpool ⟨0⟩ ⟨0⟩) etbBear ⟨0⟩ ⟨0⟩
  let gC0 := gC0.addMana ⟨0⟩ .colorless 5
  let lb0 := namedPermanent gC0 "Life Bear"
  let gC0 := gC0.becomeTapped (gC0.addCounters lb0 .plusOnePlusOne 3 |>.object! lb0.id)
  let mpC := namedPermanent gC0 "Mirrorpool"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.activate mpC.id 2)) ⟨0⟩ (.target (.permanent lb0.id))) ⟨0⟩ .pay) 40
  let lbToks := gC1.battlefield.filter (fun o => o.name == "Life Bear" && o.printed.isToken)
  let tokenCleanAndEtbFired :=
    match lbToks[0]? with
    | some tok => !tok.status.tapped && tok.status.plusOnePlusOne == 0 && gC1.power tok == 2 && life gC1 ⟨0⟩ == 23
    | none => false
  drewTwoCastOnce && tokenCleanAndEtbFired

/-! ## 5446, 5461, 5465 — `Contested War Zone` (all attacking creatures; `"you"` follows controller) -/

#guard
  -- 5461: Opponent's attacking Grizzly Bears ALSO gets +1/+0 when Player 1 activates Contested War Zone!
  let g0 := readyCreaturesEos3 (addPermanent (addPermanent eosMain3 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let g1 := skipToPending g0 .declareAttackers 40
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id])
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 3
  let wz := namedPermanent g3 "Contested War Zone"
  let g4 := passBoth (mustApply (mustApply g3 ⟨1⟩ (.activate wz.id 1)) ⟨1⟩ .pay)
  let buffedOppAttacker := g4.power (g4.object! bears.id) == 3 && g4.toughness (g4.object! bears.id) == 2
  buffedOppAttacker

/-! ## 5448 — `Shambling Vent` (redundant lifelink) -/

#guard
  -- 5448: Activating Shambling Vent twice still only gains 2 life (not 4) when it deals 2 combat damage!
  let g0 := readyCreaturesEos3 (everyColor (addPermanent eosMain3 shamblingVent ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let sv := namedPermanent g0 "Shambling Vent"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[sv.id])) .postcombatMain 60
  life g4 ⟨0⟩ == 22 && life g4 ⟨1⟩ == 18

/-! ## 5452, 5453 — `Bonders' Enclave` (power 4+ checked only at activation, not resolution) -/

#guard
  -- 5452 & 5453: Cannot activate Bonders' Enclave with only a 2/2 Grizzly Bears.
  -- With a 4/1 creature, activating succeeds; if opponent Shocks and kills the 4/1 in response,
  -- Bonders' Enclave's draw ability STILL resolves and draws a card!
  let fourOne : CardDef := fromOracle ["Glass Striker", "{2}{R}", "Creature — Warrior", "4/1"]
  let gNo := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let beNo := namedPermanent gNo "Bonders' Enclave"
  let blockedAtPower2 := isErrEos3 (gNo.apply ⟨0⟩ (.activate beNo.id 1))
  let g0 := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) fourOne ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 2) mountain ⟨0⟩
  let be := namedPermanent g0 "Bonders' Enclave"
  let striker := namedPermanent g0 "Glass Striker"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate be.id 1)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  -- Opponent casts Shock killing Glass Striker in response!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent striker.id)) ⟨1⟩ .pay) 40
  let drewAfterRemoval := !onBattlefield g3 "Glass Striker" && handSize g3 ⟨0⟩ == 1
  blockedAtPower2 && drewAfterRemoval

/-! ## 5455, 5456 — `Terrain Generator` (optional; does not count as land play for the turn) -/

#guard
  -- 5455 & 5456: Activate Terrain Generator to put Mountain from hand onto the battlefield tapped,
  -- THEN still play Forest as your normal land drop for the turn! Also verify declining leaves Mountain in hand.
  let g0 := everyColor (addToHand (addToHand (addPermanent eosMain3 terrainGenerator ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4
  let tg := namedPermanent g0 "Terrain Generator"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate tg.id 1)) ⟨0⟩ .pay)
  -- Choose Mountain to put onto the battlefield tapped (optional object choice)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id])) 40
  let putTapped := onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped
  -- Still have normal land play available -> play Forest!
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := mustApply g2 ⟨0⟩ (.playLand fr.id)
  let playedNormalLandToo := onBattlefield g3 "Forest"
  -- 5456: Declining leaves Mountain in hand!
  let gDecl := Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
  let declinedOk := !onBattlefield gDecl "Mountain" && inHand gDecl ⟨0⟩ "Mountain"
  putTapped && playedNormalLandToo && declinedOk

/-! ## 5462 — `Eldrazi Temple` (colorless Eldrazi spells & battlefield colorless Eldrazi abilities only) -/

#guard
  -- 5462: Eldrazi Temple's second mana ability adds {C}{C} spendable on colorless Eldrazi spells
  -- and activated abilities of battlefield colorless Eldrazi, NOT on colored Eldrazi spells,
  -- non-Eldrazi colorless spells, or Eldrazi cards in hand/graveyard!
  let g0 := addPermanent eosMain3 eldraziTemple ⟨0⟩ ⟨0⟩
  let et := namedPermanent g0 "Eldrazi Temple"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility et.id 1 #[.colorless, .colorless] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let colorlessEldraziSpell := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := true))
  let coloredEldraziRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := false))
  let nonEldraziColorlessRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.artifact]) (isColorless := true))
  let bfEldraziAbility := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := true) (sourceIsColorless := true))
  let handEldraziAbilityRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := false) (sourceIsColorless := true))
  colorlessEldraziSpell && coloredEldraziRejected && nonEldraziColorlessRejected &&
    bfEldraziAbility && handEldraziAbilityRejected

/-! ## Shared EOS reprint rulings — `Reflecting Pool` (`957–961`), `Scavenger Grounds` (`2845–2846`), `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), `Raging Ravine` (`4537–4538`) -/

#guard
  -- 961: Reflecting Pool alongside Power Depot produces ANY color of UNRESTRICTED mana (spendable on non-artifact spells)!
  let g0 := addPermanent (addPermanent eosMain3 reflectingPool ⟨0⟩ ⟨0⟩) powerDepot ⟨0⟩ ⟨0⟩
  let rp := namedPermanent g0 "Reflecting Pool"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana rp.id (.colored .green))
  let pool := (g1.player ⟨0⟩).manaPool
  pool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (types := #[.creature]))


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5421, "\"Land sources\" include any objects with the card type land"),
  (5470, "spend the two mana added by the last ability on the same ability or on two different abilities"),
  (5422, "Thespian's Stage will become just the \"unanimated\" land"),
  (5449, "No enters-the-battlefield abilities of the land Thespian's Stage is copying will trigger"),
  (5458, "The permanent will no longer have the first ability of Thespian's Stage"),
  (5466, "Thespian's Stage doesn't become untapped when it becomes a copy"),
  (5423, "Almost all lands are colorless"),
  (5460, "Meteor Crater's ability can't produce colorless mana"),
  (5424, "continues to be an attacking creature through the end of combat step"),
  (5427, "returned to the battlefield even if Mystifying Maze is no longer on the battlefield"),
  (5464, "doesn't have to be attacking you. It can be attacking a planeswalker"),
  (5425, "An activation cost of {X}{X} means that you pay twice X"),
  (1272, "X is 0 for the purpose of determining its mana value"),
  (5121, "Every token has mana value 0 unless it is copying something"),
  (5426, "Any \"enters\" abilities of the copied land card will trigger when Echoing Deeps enters"),
  (5430, "Echoing Deeps copies exactly what was printed on the original land card"),
  (5443, "choose to have Echoing Deeps not copy anything, it enters the battlefield untapped"),
  (5428, "nonlethal damage dealt to a creature may become lethal if you switch its power and toughness"),
  (5431, "switch Wandering Fumarole's power and toughness, then give it +2/+0 later in the turn, it's a 4/3 creature"),
  (5432, "target a 1/2 creature then give it +2/+0 later in the turn, it's a 2/3 creature"),
  (5457, "Switching a creature's power and toughness twice"),
  (5429, "Blinkmoth Nexus can be the target of its last ability after activating its middle ability"),
  (5442, "won't be able to activate its {T} abilities or attack with it that turn"),
  (1571, "won’t be able to activate its mana ability or attack with it that turn"),
  (5434, "Gaining control of Contested War Zone doesn't cause it to tap or untap"),
  (5435, "attack with it and tap it to pay for that cost. It will still attack in this case"),
  (5451, "Once Celestial Colonnade has attacked, tapping it for mana won't remove it from combat"),
  (5436, "considered a new object without access to the cards exiled by the old object"),
  (5445, "won't return that token or card from exile"),
  (2064, "Desert is a land subtype with no special meaning"),
  (5437, "modular will put a number of +1/+1 counters on the target artifact creature"),
  (5454, "Power Depot is a land, so it can only be played as a land. It cannot be cast as a spell"),
  (5463, "can't be spent to activate abilities of artifact cards in other zones"),
  (5468, "enters the battlefield with a +1/+1 counter, which does nothing while it's a land"),
  (5438, "legend rule\" won't put the extras into that player's graveyard until just before the starting player gets priority"),
  (437, "starting player takes all such actions first in any order"),
  (5444, "If you control three artifacts as the ability resolves, you gain 1 life"),
  (5450, "If you don't control three or more artifacts, it won't trigger"),
  (5467, "checked only as you activate it. It's not checked again as the ability resolves"),
  (1451, "story spotlights"),
  (5433, "token copies exactly what's printed on the original creature and nothing else"),
  (5439, "enters the battlefield as a copy of whatever that creature is copying"),
  (5440, "If the copied spell has an X whose value was determined as it was cast"),
  (5441, "If the copied spell is modal"),
  (5447, "can target (and copy) any instant or sorcery spell, not just one with targets"),
  (5459, "The copy is created on the stack, so it's not cast"),
  (5469, "You can't choose to pay any additional costs for the copy"),
  (784, "Any enters abilities of the copied creature will trigger when the token enters"),
  (844, "The copy will have the same targets as the spell it's copying unless you choose new ones"),
  (1286, "If the copied creature has {X} in its mana cost, X is 0"),
  (5446, "last ability to resolve will determine who ends up controlling Contested War Zone"),
  (5461, "affects all attacking creatures, not just those you control"),
  (5465, "always refers to the permanent's current controller"),
  (5448, "Multiple instances of lifelink on the same creature are redundant"),
  (5452, "opponents can't try to change whether you control a creature with power 4 or greater"),
  (5453, "doesn't check again at any point whether you control a creature with power 4 or greater"),
  (5455, "does not count as your one land play for the turn"),
  (5456, "Putting the card onto the battlefield is optional"),
  (5462, "can't be spent to activate abilities of Eldrazi sources that aren't on the battlefield"),
  (957, "checks the effects of all mana-producing abilities of lands you control"),
  (958, "Multiple Reflecting Pools won’t help each other produce mana"),
  (959, "Any change to a land’s type or abilities gained by a land"),
  (960, "The types of mana are white, blue, black, red, green, and colorless"),
  (961, "doesn’t care about any restrictions or riders your lands put on the mana they produce, such as those of Plaza of Heroes or Power Depot"),
  (2845, "The sacrificed Desert will be in your graveyard to be exiled"),
  (2846, "you can sacrifice that Desert to pay the cost for its own ability"),
  (3826, "fewer than two other lands, you must sacrifice each land you control, including Lotus Field"),
  (4516, "If either permanent becomes an illegal target, no counter is removed or put"),
  (4517, "The two target permanents don't have to share a type"),
  (4518, "counter is removed from the first permanent and put on the second"),
  (4519, "choose which kind of counter to move as that ability resolves"),
  (4537, "Any +1/+1 counters put on Raging Ravine remain on it even after it stops being a creature"),
  (4538, "activated multiple times in a turn, it will get that many instances")
] == none

end Mtg.Engine.EosRulingTests.Part3
