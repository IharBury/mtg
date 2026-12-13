import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 6654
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

#guard (eocRuling 5295).comment.contains "enters the battlefield attacking hasn't attacked that combat"
#guard (eocRuling 5348).comment.contains "additional combat phase will happen before your regular combat phase"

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

#guard (eocRuling 5296).comment.contains "phased-out token will phase in at the beginning of its controller's untap step"
#guard (eocRuling 5306).comment.contains "Choices made for permanents as they entered the battlefield are remembered"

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

#guard (eocRuling 5297).comment.contains "commit only one crime per spell or ability they control"
#guard (eocRuling 5298).comment.contains "targets at least one opponent, at least one permanent, spell, or ability an opponent controls"
#guard (eocRuling 5305).comment.contains "Changing the target or targets of a spell or ability won't affect"
#guard (eocRuling 5310).comment.contains "trigger at the same time as an ability that triggers whenever you commit a crime"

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

#guard (eocRuling 5299).comment.contains "Any \"enters\" abilities of the copied permanent will trigger"
#guard (eocRuling 5308).comment.contains "Except for also being an artifact, Phyrexian Metamorph copies exactly"
#guard (eocRuling 5320).comment.contains "copies a noncreature artifact, it is no longer a creature"
#guard (eocRuling 5321).comment.contains "You may choose only a permanent that's already on the battlefield"
#guard (eocRuling 5344).comment.contains "enters as whatever the chosen creature copied, except it's also an artifact"
#guard (eocRuling 5345).comment.contains "X is considered to be zero"
#guard (eocRuling 5346).comment.contains "Phyrexian Metamorph is not a token"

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

#guard (eocRuling 5300).comment.contains "may choose to sacrifice zero other permanents"
#guard (eocRuling 5333).comment.contains "put one into your graveyard before you can sacrifice anything"
#guard (eocRuling 5335).comment.contains "return that card to its owner's library first"
#guard (eocRuling 5337).comment.contains "won't be put onto the stack until after you've drawn cards"
#guard (eocRuling 5339).comment.contains "put it into the command zone before its ability puts it into your library"
#guard (eocRuling 5340).comment.contains "leaves the graveyard or exile while its last ability is on the stack"
#guard (eocRuling 5342).comment.contains "two or fewer cards in their library, the God is put on the bottom"
#guard (eocRuling 5353).comment.contains "you decide whether to put that card into its owner's library"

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

#guard (eocRuling 5301).comment.contains "must double each kind of counter on the permanents it targets"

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

#guard (eocRuling 5302).comment.contains "Because Wastes is a basic land"
#guard (eocRuling 5303).comment.contains "Casting the target card causes it to leave your graveyard and become a new object"
#guard (eocRuling 5304).comment.contains "Changeling is a characteristic-defining ability. It functions in all zones"
#guard (eocRuling 5307).comment.contains "Empowered Autogenerator's activated ability is a mana ability"
#guard (eocRuling 5309).comment.contains "use its power from when it was last on the battlefield"
#guard (eocRuling 5311).comment.contains "doesn't allow you to play lands on other players' turns"
#guard (eocRuling 5312).comment.contains "Horizon Explorer's last ability will trigger once for each player you attack"
#guard (eocRuling 5313).comment.contains "Baloth Prime leaves the battlefield at the same time as you sacrifice"
#guard (eocRuling 5314).comment.contains "Centaur Vinecrasher and a land card are put into your graveyard at the same time"
#guard (eocRuling 5315).comment.contains "doesn't count as \"crewing\" that Vehicle"
#guard (eocRuling 5316).comment.contains "base power and toughness will be set to 3/3"
#guard (eocRuling 5317).comment.contains "Effects that allow you to \"cast\" a card don't allow you to play a land card"
#guard (eocRuling 5318).comment.contains "Use the number of charge counters on it as it last existed on the battlefield"
#guard (eocRuling 5319).comment.contains "If Kilo is tapped to station a permanent, its last ability will resolve before"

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

#guard (eocRuling 5322).comment.contains "using Scouring Swarm's copiable values from when it was last on the battlefield"
#guard (eocRuling 5323).comment.contains "Soul of Windgrace enters the battlefield attacking, its first ability triggers only once"
#guard (eocRuling 5324).comment.contains "Surge Conductor's ability will trigger for each of those nontoken artifacts"
#guard (eocRuling 5325).comment.contains "Szarel leaves the battlefield at the same time as you sacrifice"
#guard (eocRuling 5326).comment.contains "use its power as it last existed on the battlefield to determine how many +1/+1 counters"
#guard (eocRuling 5327).comment.contains "If Tear Asunder is kicked, it can target any nonland permanent"
#guard (eocRuling 5328).comment.contains "Threefold Thunderhulk leaves the battlefield while its triggered ability is on the stack"
#guard (eocRuling 5329).comment.contains "always enters untapped if you control Horizon Explorer"
#guard (eocRuling 5330).comment.contains "value of that X is 0"
#guard (eocRuling 5331).comment.contains "Mayhem Devil's ability will resolve before that spell or ability"
#guard (eocRuling 5332).comment.contains "must get one of each kind of counter they already have"
#guard (eocRuling 5334).comment.contains "If a spell has multiple instances of sunburst, each one applies"
#guard (eocRuling 5336).comment.contains "Splendid Reclamation's effect puts that land onto the battlefield tapped"
#guard (eocRuling 5338).comment.contains "The Gitrog Monster's last ability triggers only once"
#guard (eocRuling 5341).comment.contains "put into its owner's graveyard as a state-based action before"
#guard (eocRuling 5343).comment.contains "each instance of sunburst works separately"
#guard (eocRuling 5347).comment.contains "The Mycosynth Gardens becomes a copy of whatever that artifact copied"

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

#guard (eocRuling 5349).comment.contains "use the value chosen for X when calculating that spell's mana value"
#guard (eocRuling 5350).comment.contains "each opponent may choose to sacrifice any permanent they control that shares any card type"
#guard (eocRuling 5351).comment.contains "new top card won't be revealed until you finish doing so"
#guard (eocRuling 5352).comment.contains "mana spent to pay those costs will count"
#guard (eocRuling 5354).comment.contains "If you control more than one Oracle of Mul Daya, the effects of their first abilities are cumulative"
#guard (eocRuling 5355).comment.contains "stays on top of your library"
#guard (eocRuling 5356).comment.contains "new top card is another land card, you can play that one too"
#guard (eocRuling 5357).comment.contains "If you sacrifice Korvold, its last ability triggers"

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

#guard (eocRuling 5358).comment.contains "If you sacrifice Mayhem Devil, its ability triggers"
#guard (eocRuling 5359).comment.contains "Korvold's last ability will resolve before that spell or ability"
#guard (eocRuling 5360).comment.contains "you can attack with Korvold. You won't sacrifice anything"
#guard (eocRuling 5361).comment.contains "Wastes must be in your card pool"
#guard (eocRuling 5362).comment.contains "exiled as you leave the game"
#guard (eocRuling 5363).comment.contains "will enter as a copy of whatever Scouring Swarm is copying"
#guard (eocRuling 5364).comment.contains "Juri's first ability doesn't allow you to sacrifice any permanents"
#guard (eocRuling 5365).comment.contains "Korvold's last ability is a triggered ability, not an activated ability"
#guard (eocRuling 5366).comment.contains "Long-Range Sensor's first ability will trigger once for each player you attack"
#guard (eocRuling 5367).comment.contains "check if there are thirty or more counters among artifacts and creatures you control"
#guard (eocRuling 5368).comment.contains "Mayhem Devil itself doesn't allow any player to sacrifice any permanents"
#guard (eocRuling 5369).comment.contains "counts times that creature attacked before Moraug was on the battlefield"
#guard (eocRuling 5370).comment.contains "The first time a creature attacks in a turn, the +1/+0 bonus will apply"
#guard (eocRuling 5371).comment.contains "In all other zones, it's a 0/0 creature card"
#guard (eocRuling 5372).comment.contains "Once Pentad Prism has run out of charge counters, it remains on the battlefield"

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

#guard (eocRuling 5373).comment.contains "opponents can't try to change by how much Emry's cost is reduced"
#guard (eocRuling 5374).comment.contains "Oracle of Mul Daya doesn't change the times when you can play a land card"
#guard (eocRuling 5375).comment.contains "counts the number of land cards in your graveyard as it resolves"
#guard (eocRuling 5376).comment.contains "including Steel Overseer"
#guard (eocRuling 5377).comment.contains "Sunburst checks what mana was actually spent to cast the spell"
#guard (eocRuling 5378).comment.contains "Sunburst checks what mana was actually spent to cast the spell"
#guard (eocRuling 5379).comment.contains "Swan Song can target a spell that can't be countered"
#guard (eocRuling 5380).comment.contains "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"
#guard (eocRuling 5381).comment.contains "doesn't change the times when you can play those land cards"
#guard (eocRuling 5382).comment.contains "copies exactly what was printed on the original artifact"
#guard (eocRuling 5383).comment.contains "works in all zones, not just on the battlefield"
#guard (eocRuling 5384).comment.contains "Colorless is not a color"
#guard (eocRuling 5385).comment.contains "reduces only the generic mana in Emry's cost"
#guard (eocRuling 5386).comment.contains "cumulative with similar effects"
#guard (eocRuling 5387).comment.contains "mana value of a creature token is 0"
#guard (eocRuling 5388).comment.contains "sacrifice of a land is part of the cost of casting Harrow"
#guard (eocRuling 5389).comment.contains "doesn't have to have resolved yet or at all"
#guard (eocRuling 5390).comment.contains "subtype Shapeshifter that appears on the type line"
#guard (eocRuling 5391).comment.contains "token copy will have Scouring Swarm's abilities"
#guard (eocRuling 5392).comment.contains "doesn't copy whether Scouring Swarm is tapped or untapped"
#guard (eocRuling 5393).comment.contains "resolves before the spell that caused it to trigger"
#guard (eocRuling 5394).comment.contains "do not count toward your normal one land you can play each turn"
#guard (eocRuling 5395).comment.contains "value of X is determined only once, as Formless Genesis resolves"
#guard (eocRuling 5396).comment.contains "There won't be an additional main phase after the additional combat phase"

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

#guard (eocRuling 5397).comment.contains "reduce only the generic portion of the artifact spell's total cost"
#guard (eocRuling 5398).comment.contains "doesn't change the mana cost or mana value of an artifact spell"
#guard (eocRuling 5399).comment.contains "Land cards in your graveyard can't be returned this way"
#guard (eocRuling 5400).comment.contains "mana value of the spell remains unchanged"
#guard (eocRuling 5401).comment.contains "put another counter on it for each counter it already has"
#guard (eocRuling 5402).comment.contains "Wastes is not a land type"
#guard (eocRuling 5403).comment.contains "If one of those players can't discard a card (such as by having no cards in hand), that player must sacrifice a permanent"
#guard (eocRuling 5404).comment.contains "You may use the retrace ability to cast it again"
#guard (eocRuling 5405).comment.contains "reveal each one before you draw it"
#guard (eocRuling 5406).comment.contains "Golem Foundry's first ability triggers and goes on the stack on top of it"
#guard (eocRuling 5407).comment.contains "activate the last ability only if World Breaker is in your graveyard"
#guard (eocRuling 5408).comment.contains "choose no targets if you don't want to double the counters"
#guard (eocRuling 5409).comment.contains "choose not to copy anything"
#guard (eocRuling 5410).comment.contains "choose to find one basic land card with Myriad Landscape's last ability"
#guard (eocRuling 5411).comment.contains "choose the land card as the triggered ability resolves"
#guard (eocRuling 5412).comment.contains "You control Mayhem Devil's triggered ability and choose the target"
#guard (eocRuling 5413).comment.contains "do not have to find a mountain or forest card"
#guard (eocRuling 5414).comment.contains "a second \"reflexive\" ability triggers when you discard one or more land cards this way"
#guard (eocRuling 5415).comment.contains "activate Soul of Windgrace's last ability even if it's already tapped"
#guard (eocRuling 5416).comment.contains "search for any land card with one of the basic land types, even if that land isn't a basic land"
#guard (eocRuling 5417).comment.contains "must follow the normal timing permissions and restrictions for the target artifact card"
#guard (eocRuling 5418).comment.contains "pay all costs and follow all timing rules for cards cast with the permission granted by Exploration Broodship"
#guard (eocRuling 5419).comment.contains "pay all costs and follow all timing rules for cards played with the permission granted by Evendo Brushrazer"
#guard (eocRuling 5420).comment.contains "Only count the cards that are land cards in the graveyard. If a player sacrifices a land token, you won't draw a card for it"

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

end Mtg.Engine.EocRulingTests.Part3
