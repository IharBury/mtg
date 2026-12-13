import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelsSpiderManSpe
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

-- Merged from SpeOracleTests.lean
/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPE) is recorded in `uniqueOracleRulings`. Full SPE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPE rulings live in `Mtg.Engine.SpeOracleTests2`
and `Mtg.Engine.Tests.MarvelsSpiderManSpe`.
-/

namespace Mtg.Engine.SpeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueSpeOracleRulingCount == 14
#guard uniqueSpeOracleRulings.all (fun r => (speRuling r.id).id == r.id)
#guard uniqueSpeOracleRulings.all (fun r => r.sets.any (· == "spe"))
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8

end Mtg.Engine.SpeRulingTests.Part1

-- Merged from SpeOracleTests2.lean
/-
# Engine behavior for Magic: The Gathering | Marvel's Spider-Man (SPE) judge rulings (part 2)

Live `Game` checks for every official Gatherer SPE Oracle ruling (`5044`–`5051`
plus shared SPE rulings `2756`–`2760` and `4229`):
- **`Ghost-Spider, Gwen Stacy`** (`5044`): counts attacking creatures on
  resolution, reflecting creatures removed from combat in response.
- **`Pumpkin Bombs`** (`5045`, `5046`): discarding two cards is part of the
  activation cost (rejected with fewer than two cards in hand), and when
  Pumpkin Bombs leaves the battlefield before resolution, damage uses the
  number of fuse counters on it as it last existed on the battlefield
  (CR 608.2h).
- **`Prowler, Misguided Mentor`** (`5047`): power-2-or-less blocking
  restriction applies only when blockers are declared; shrinking a legal
  blocker afterward does not un-block Prowler.
- **`Spider-Man, Miles Morales`** (`5048`): enters-or-attacks trigger fires
  only for Miles Morales himself, not when another creature with "Spider-Man"
  in its name enters or attacks.
- **`Sensational Spider-Man`** (`5049`, `5051`, `4229`): up to three stun
  counters may be removed across permanents you control and permanents
  opponents control (including one from each of three different permanents),
  drawing cards equal to the number removed; stun counters replace untapping.
- **`Double Trouble`** (`5050`): each creature you control gets `+X/+0` locked
  in from its resolution-time power (CR 701.10a–c), including negative power.
- **`MJ, Rising Star`** (`2756`–`2760`): live gameplay checks for simultaneous
  lethal-damage SBA timing (`2756`), single multi-life gain batching (`2757`),
  two separate lifelink attackers vs. one lifelink+trample attacker splitting
  damage across blocker and defending player (`2758`), `"for each"` single
  life-gain event (`2759`), and Two-Headed Giant teammate life gain not
  triggering MJ (`2760`).
-/

namespace Mtg.Engine.SpeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def speMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpe {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpe (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpe (mustApply g g.priority .pass) n

private def readyCreaturesSpe (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5044 — `Ghost-Spider, Gwen Stacy` (resolution-time attacker count) -/

#guard (speRuling 5044).comment.contains "Count the number of attacking creatures as Ghost-Spider's ability resolves"

#guard
  -- 5044: Attack with Ghost-Spider + Grizzly Bears + Hill Giant (3 attackers).
  -- In response to Ghost-Spider's attack trigger, opponent casts Lightning Bolt killing
  -- Grizzly Bears (removing it from combat). Trigger resolves dealing 2 damage (not 3)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain ghostSpiderGwenStacy ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 lightningBolt ⟨1⟩
  let gs := namedPermanent g0 "Ghost-Spider, Gwen Stacy"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[gs.id, bears.id, giant.id] (some ⟨1⟩) #[] #[] #[])
  -- Player 0 passes priority with Ghost-Spider's trigger on the stack; Player 1 bolts Grizzly Bears!
  let g3 := withMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .red 1
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let g4 := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay
  -- Resolve Bolt (killing Bears), then resolve Ghost-Spider's trigger -> deals 2 damage to Player 1!
  let g5 := Idle.settle g4 40
  !onBattlefield g5 "Grizzly Bears" && (g5.player ⟨1⟩).life == 18

/-! ## 5045, 5046 — `Pumpkin Bombs` (discard-2 cost & departed-source fuse counter LKI) -/

#guard (speRuling 5045).comment.contains "Discarding two cards is part of the cost of the ability, so you can't activate"
#guard (speRuling 5046).comment.contains "If Pumpkin Bombs is no longer on the battlefield as its ability resolves, use the number of fuse counters"

#guard
  -- 5045: Cannot activate Pumpkin Bombs with 0 or 1 card in hand; with 2 cards in hand,
  -- discards both as cost, draws 3, puts 1 fuse counter, deals 1 damage, and opponent gains control!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let rej0 := isErrSpe (g0.apply ⟨0⟩ (.activate pb.id 0))
  let g1 := addToHand g0 mountain ⟨0⟩
  let rej1 := isErrSpe (g1.apply ⟨0⟩ (.activate pb.id 0))
  let g2 := addToHand g1 forest ⟨0⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate pb.id 0)
  let g4 := mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g4 ⟨0⟩ "Mountain"
  let frst := handCardNamed g4 ⟨0⟩ "Forest"
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  let g6 := Idle.settle g5 40
  let pbAfter := namedPermanent g6 "Pumpkin Bombs"
  rej0 && rej1 &&
    (g6.player ⟨0⟩).hand.size == 3 &&
    pbAfter.status.fuse == 1 &&
    (g6.player ⟨1⟩).life == 19 &&
    g6.controllerOf pbAfter == some ⟨1⟩

#guard
  -- 5046: Pumpkin Bombs has 2 fuse counters; player activates it (stacking the ability).
  -- Before resolution, another fuse counter is added (3 total) and Pumpkin Bombs is destroyed!
  -- On resolution: draws 3, deals 3 damage using LKI fuse counters as it last existed on battlefield!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let g1 := g0.recordPutCounters pb.id .fuse 2
  let g2 := mustApply g1 ⟨0⟩ (.activate pb.id 0)
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g3 ⟨0⟩ "Mountain"
  let frst := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  -- In response: put 1 more fuse counter (3 total) and destroy Pumpkin Bombs before resolution!
  let g5 := g4.recordPutCounters pb.id .fuse 1
  let pbLive := namedPermanent g5 "Pumpkin Bombs"
  let g6 := g5.destroyPermanent pbLive
  let g7 := Idle.settle g6 40
  !onBattlefield g7 "Pumpkin Bombs" &&
    inGraveyard g7 ⟨0⟩ "Pumpkin Bombs" &&
    (g7.player ⟨0⟩).hand.size == 3 &&
    (g7.player ⟨1⟩).life == 17

/-! ## 5047 — `Prowler, Misguided Mentor` (blocking restriction checked at declare blockers only) -/

#guard (speRuling 5047).comment.contains "Prowler's first ability applies only at the time blockers are declared"

#guard
  -- 5047: Grizzly Bears (power 2) CANNOT block Prowler; Rumbling Baloth (4/4) CAN block Prowler.
  -- Shrinking the blocking Baloth by -3/-0 after blockers are declared keeps Prowler blocked
  -- (so Prowler deals no combat damage to defending player and does not trigger)!
  let shrinkDef : CardDef := fromOracle [
    "Chill Touch",
    "{U}",
    "Instant",
    "Target creature gets -3/-0 until end of turn."
  ]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain prowlerMisguidedMentor ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shrinkDef ⟨0⟩
  let prowler := namedPermanent g0 "Prowler, Misguided Mentor"
  let bears := namedPermanent g0 "Grizzly Bears"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[prowler.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  -- 2/2 Bears cannot block Prowler
  let smallBlockedRejected := isErrSpe (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, prowler.id)]))
  -- 4/4 Baloth legally blocks Prowler
  let g4 := withMana (mustApply g3 ⟨1⟩ (.declareBlockers #[(baloth.id, prowler.id)])) ⟨0⟩ .blue 1
  -- Now shrink Baloth by -3/-0 (to 1/4) during declare blockers step
  let shrink := handCardNamed g4 ⟨0⟩ "Chill Touch"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast shrink.id))
    ⟨0⟩ (.target (.permanent baloth.id))) ⟨0⟩ .pay) 40
  let balothAfterShrink := namedPermanent g5 "Rumbling Baloth"
  let stillBlocking := g5.power balothAfterShrink == 1 && !balothAfterShrink.status.blocking.isEmpty
  -- Advance past combat damage -> defending player stays at 20 life!
  let g6 := skipTo g5 .postcombatMain 60
  smallBlockedRejected && stillBlocking && (g6.player ⟨1⟩).life == 20

/-! ## 5048 — `Spider-Man, Miles Morales` (triggers only for himself, not other Spider-Man cards) -/

#guard (speRuling 5048).comment.contains "triggers only when he enters or attacks, not when any other creature named Spider-Man enters or attacks"

#guard
  -- 5048: Miles Morales is on battlefield with Grizzly Bears. Casting Spider-Man, Peter Parker
  -- (and attacking with Peter Parker alone) does NOT trigger Miles Morales!
  -- Attacking with Miles Morales himself DOES put +1/+1 counters on other creatures and grant trample!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withMana (addToHand g0 spiderManPeterParker ⟨0⟩) ⟨0⟩ .white 5
  let ppHand := handCardNamed g0 ⟨0⟩ "Spider-Man, Peter Parker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 40
  -- Peter Parker entered -> Grizzly Bears still has 0 +1/+1 counters and no trample!
  let bearsAfterPpEnter := namedPermanent g1 "Grizzly Bears"
  let noTriggerOnOtherEnter := bearsAfterPpEnter.status.plusOnePlusOne == 0 && !g1.hasTrample bearsAfterPpEnter
  -- Attack with Peter Parker (ready) alone -> still no Miles trigger!
  let g2 := readyCreaturesSpe g1
  let pp := namedPermanent g2 "Spider-Man, Peter Parker"
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.declareAttackers #[pp.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsAfterPpAtk := namedPermanent g4 "Grizzly Bears"
  let noTriggerOnOtherAtk := bearsAfterPpAtk.status.plusOnePlusOne == 0 && !g4.hasTrample bearsAfterPpAtk
  -- On a fresh combat, attack with Miles Morales -> Grizzly Bears gets +1/+1 counter and trample!
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let miles := namedPermanent gA0 "Spider-Man, Miles Morales"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.declareAttackers #[miles.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsBoosted := namedPermanent gA2 "Grizzly Bears"
  let milesSelf := namedPermanent gA2 "Spider-Man, Miles Morales"
  noTriggerOnOtherEnter && noTriggerOnOtherAtk &&
    bearsBoosted.status.plusOnePlusOne == 1 &&
    gA2.hasTrample bearsBoosted &&
    milesSelf.status.plusOnePlusOne == 0

/-! ## 5049, 5051, 4229 — `Sensational Spider-Man` (cross-permanent capped stun removal & stun untap replacement) -/

#guard (speRuling 5049).comment.contains "The stun counters don't need to be removed from the same permanent"
#guard (speRuling 5051).comment.contains "You may remove stun counters from permanents you control as well as ones your opponents control"
#guard (speRuling 4229).comment.contains "One or more stun counters on a permanent create a single replacement effect"

#guard
  -- 5049 & 5051: Opponent controls 3 creatures (each with 2 stun counters); you control a permanent
  -- with 1 stun counter. Sensational Spider-Man attacks, taps opp's Grizzly Bears (+1 stun -> 3),
  -- then removes 1 stun counter from YOUR permanent and 1 from EACH of two different opp permanents
  -- (3 total across 3 permanents -> auto-commits at cap 3 and draws 3 cards)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩)
      amateurHero ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let hero := namedPermanent g0 "Amateur Hero"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := g0.recordPutCounters hero.id .stun 1
  let g1 := g1.recordPutCounters bears.id .stun 2
  let g1 := g1.recordPutCounters giant.id .stun 2
  let g1 := g1.recordPutCounters wurm.id .stun 2
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  -- Target defending player's Grizzly Bears
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  -- Resolve until removeCountersAmong prompt
  let g5 := passUntilPendingSpe g4 10
  -- Pick 1 stun counter from own Amateur Hero, 1 from opp's Hill Giant, 1 from opp's Craw Wurm
  let pickFor (g : Game) (oid : ObjectId) : Game :=
    match g.pending with
    | .resolutionChoice p (.chooseOption (.removeCountersAmong opts _ _ _)) =>
      match opts.findIdx? (fun (id, k) => id == oid && k == .stun) with
      | some idx => mustApply g p (.chooseMode idx)
      | none => g
    | _ => g
  let g6 := pickFor g5 hero.id
  let g7 := pickFor g6 giant.id
  let g8 := Idle.settle (pickFor g7 wurm.id) 40
  (namedPermanent g8 "Grizzly Bears").status.tapped &&
    (namedPermanent g8 "Grizzly Bears").status.stun == 3 &&
    (namedPermanent g8 "Amateur Hero").status.stun == 0 &&
    (namedPermanent g8 "Hill Giant").status.stun == 1 &&
    (namedPermanent g8 "Craw Wurm").status.stun == 1 &&
    (g8.player ⟨0⟩).hand.size == 3

#guard
  -- 5049 (0 removed) & 4229 (stun counter untap replacement): declining immediately draws 0 cards,
  -- and the tapped opponent creature with a stun counter stays tapped during opponent's untap step
  -- while removing 1 stun counter instead!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  let g4 := passUntilPendingSpe g3 10
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let drewZero := (g5.player ⟨0⟩).hand.size == 0
  let tappedWithStun := (namedPermanent g5 "Grizzly Bears").status.tapped &&
    (namedPermanent g5 "Grizzly Bears").status.stun == 1
  -- Advance to Player 1's precombatMain -> stun counter replaced untapping (still tapped, 0 stun)!
  let g6 := skipTo g5 .precombatMain 120
  let bearsNext := namedPermanent g6 "Grizzly Bears"
  drewZero && tappedWithStun && g6.activePlayer == ⟨1⟩ &&
    bearsNext.status.tapped && bearsNext.status.stun == 0

/-! ## 5050 — `Double Trouble` (CR 701.10a–c power doubling locked at resolution) -/

#guard (speRuling 5050).comment.contains "To double a creature's power, that creature gets +X/+0, where X is that creature's power as Double Trouble resolves"

#guard
  -- 5050: Control Grizzly Bears (2/2) and Hill Giant (3/3); opponent controls Craw Wurm (6/4).
  -- Cast Double Trouble -> Bears becomes 4/2 (+2/+0), Giant becomes 6/3 (+3/+0), opp Wurm stays 6/4!
  -- Pumping Bears afterward with Giant Growth (+3/+3) yields 7/5 (the +2/+0 bonus does NOT recompute).
  let g0 := addPermanent (addPermanent (addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 doubleTrouble ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ .red 5) ⟨0⟩ .green 1
  let dt := handCardNamed g0 ⟨0⟩ "Double Trouble"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let giant1 := namedPermanent g1 "Hill Giant"
  let wurm1 := namedPermanent g1 "Craw Wurm"
  let doubledOk :=
    g1.power bears1 == 4 && g1.toughness bears1 == 2 &&
    g1.power giant1 == 6 && g1.toughness giant1 == 3 &&
    g1.power wurm1 == 6 && g1.toughness wurm1 == 4
  -- Giant Growth on Bears after Double Trouble resolves -> 4+3 = 7 power, 2+3 = 5 toughness
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gg.id))
    ⟨0⟩ (.target (.permanent bears1.id))) ⟨0⟩ .pay) 40
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let lockedBonusOk := g2.power bears2 == 7 && g2.toughness bears2 == 5
  -- Negative power check (CR 701.10c): shrink a 2/2 by -4/-0 (to -2/2), then double -> -4/2!
  let shrink4Def : CardDef := fromOracle [
    "Deep Freeze",
    "{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn."
  ]
  let gN0 := addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gN0 := withMana (withMana (addToHand (addToHand gN0 shrink4Def ⟨0⟩) doubleTrouble ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .red 5
  let nBears := namedPermanent gN0 "Grizzly Bears"
  let sh4 := handCardNamed gN0 ⟨0⟩ "Deep Freeze"
  let gN1 := Idle.settle (mustApply (mustApply (mustApply gN0 ⟨0⟩ (.cast sh4.id))
    ⟨0⟩ (.target (.permanent nBears.id))) ⟨0⟩ .pay) 40
  let dtN := handCardNamed gN1 ⟨0⟩ "Double Trouble"
  let gN2 := Idle.settle (mustApply (mustApply gN1 ⟨0⟩ (.cast dtN.id)) ⟨0⟩ .pay) 40
  let negDoubledOk := gN2.power (namedPermanent gN2 "Grizzly Bears") == -4
  doubledOk && lockedBonusOk && negDoubledOk

/-! ## 2756–2760 — `MJ, Rising Star` (shared SPE rulings) -/

#guard (speRuling 2756).comment.contains "If MJ, Rising Star is dealt lethal damage at the same time that you gain life"
#guard (speRuling 2757).comment.contains "The ability of MJ, Rising Star triggers just once for each life-gaining event"
#guard (speRuling 2758).comment.contains "Each creature with lifelink dealing combat damage causes a separate life-gaining event"
#guard (speRuling 2759).comment.contains "that life is gained as one event and MJ, Rising Star's ability triggers only once"
#guard (speRuling 2760).comment.contains "In a Two-Headed Giant game, life gained by your teammate won't cause MJ, Rising Star's ability"

#guard
  -- 2756: MJ, Rising Star (1/3) is dealt 3 lethal combat damage by Hill Giant (3/3) at the same time
  -- an attacking lifelink creature gains you 2 life -> SBAs kill MJ before her trigger can save her.
  let llScout : CardDef := fromOracle ["Lifelink Scout", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llScout ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let mj := namedPermanent g0 "MJ, Rising Star"
  let ll := namedPermanent g0 "Lifelink Scout"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[mj.id, ll.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(giant.id, mj.id)])
  let g5 := skipTo g4 .postcombatMain 80
  !onBattlefield g5 "MJ, Rising Star" &&
    inGraveyard g5 ⟨0⟩ "MJ, Rising Star" &&
    (g5.player ⟨0⟩).life == 22

#guard
  -- 2757: Gaining 2 life from Amateur Hero is a single life-gain event -> MJ gets 1 counter (not 2).
  let g0 := addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 amateurHero ⟨0⟩) ⟨0⟩ .white 3
  let ah := handCardNamed g0 ⟨0⟩ "Amateur Hero"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ah.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 22 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2758: Two creatures with lifelink dealing combat damage simultaneously trigger MJ twice (2 counters),
  -- whereas one creature with lifelink + trample dealing combat damage to both a blocker and the defending
  -- player simultaneously is one life-gaining event and triggers MJ only once (1 counter).
  let llA : CardDef := fromOracle ["Lifelink Alpha", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let llB : CardDef := fromOracle ["Lifelink Beta", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llA ⟨0⟩ ⟨0⟩) llB ⟨0⟩ ⟨0⟩)
  let a := namedPermanent gA0 "Lifelink Alpha"
  let b := namedPermanent gA0 "Lifelink Beta"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := mustApply gA1 ⟨0⟩ (.declareAttackers #[a.id, b.id] (some ⟨1⟩) #[] #[] #[])
  let gA3 := skipTo gA2 .postcombatMain 80
  let twoLifelinkersOk :=
    (gA3.player ⟨0⟩).life == 24 && (namedPermanent gA3 "MJ, Rising Star").status.plusOnePlusOne == 2
  let llTrample : CardDef := fromOracle ["Lifelink Charger", "{2}{W}{G}", "Creature — Beast", "4/4", "Lifelink, trample"]
  let gB0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llTrample ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let ch := namedPermanent gB0 "Lifelink Charger"
  let bears := namedPermanent gB0 "Grizzly Bears"
  let gB1 := skipToPending gB0 .declareAttackers 40
  let gB2 := mustApply gB1 ⟨0⟩ (.declareAttackers #[ch.id] (some ⟨1⟩) #[] #[] #[])
  let gB3 := skipToPending gB2 .declareBlockers 40
  let gB4 := mustApply gB3 ⟨1⟩ (.declareBlockers #[(bears.id, ch.id)])
  let gB5 := skipTo gB4 .postcombatMain 80
  let singleTrampleSplitOk :=
    (gB5.player ⟨0⟩).life == 24 && (gB5.player ⟨1⟩).life == 18 &&
    !onBattlefield gB5 "Grizzly Bears" &&
    (namedPermanent gB5 "MJ, Rising Star").status.plusOnePlusOne == 1
  twoLifelinkersOk && singleTrampleSplitOk

#guard
  -- 2759: Gaining life "for each" creature you control (3 creatures -> 3 life) is one event -> 1 counter.
  let forEachGain : CardDef := fromOracle ["Herd Blessing", "{1}{W}", "Sorcery", "You gain 1 life for each creature you control."]
  let g0 := addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 forEachGain ⟨0⟩) ⟨0⟩ .white 2
  let sp := handCardNamed g0 ⟨0⟩ "Herd Blessing"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 23 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2760: In Two-Headed Giant, life gained by your teammate raises team life but does NOT trigger MJ,
  -- whereas life gained by MJ's controller DOES trigger MJ.
  let g0 := addPermanent (skipTo miniTwoHeadedGiant .precombatMain 40) mjRisingStar ⟨0⟩ ⟨0⟩
  let gTeammate := g0.gainLife ⟨1⟩ 3
  let teammateNoTrig :=
    (gTeammate.player ⟨0⟩).life == 33 &&
    !(gTeammate.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star")
  let gSelf := g0.gainLife ⟨0⟩ 3
  let selfTriggers :=
    (gSelf.player ⟨0⟩).life == 33 &&
    gSelf.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star"
  teammateNoTrig && selfTriggers

end Mtg.Engine.SpeRulingTests.Part2
