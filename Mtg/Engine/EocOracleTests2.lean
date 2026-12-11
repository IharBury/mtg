import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5295–5357` (plus shared EOC rulings).
-/

namespace Mtg.Engine.EocRulingTests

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

end Mtg.Engine.EocRulingTests
