import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from EoeOracleTests.lean
/-!
# Edge of Eternities (EOE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities* (EOE) is recorded
in `uniqueOracleRulings`. Full EOE catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOE rulings live in `Mtg.Engine.EoeOracleTests2`,
`Mtg.Engine.EoeOracleTests3`, `Mtg.Engine.EoeOracleTests4`, and
`Mtg.Engine.Tests.EdgeOfEternities`.
-/

namespace Mtg.Engine.EoeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueEoeOracleRulingCount == 257
#guard uniqueEoeOracleRulings.all (fun r => (eoeRuling r.id).id == r.id)
#guard uniqueEoeOracleRulings.all (fun r => r.sets.any (· == "eoe"))
#guard (uniqueEoeOracleRulings.filter (fun r => r.id ≥ 5095)).size == 200

end Mtg.Engine.EoeRulingTests.Part1

-- Merged from EoeOracleTests2.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5095–5161` (plus shared EOE rulings).
-/

namespace Mtg.Engine.EoeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain2 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5095 — `Focus Fire` (Spacecraft creature counted once) -/

#guard (eoeRuling 5095).comment.contains "counts only once toward the value of X"

#guard
  -- Atmospheric Greenhouse with 8+ charge counters is BOTH a Spacecraft and a creature:
  -- Focus Fire deals 2 + 1 = 3 damage (NOT 2 + 2 = 4)! (Giant Spider has reach and 4 toughness.)
  let g0 := addPermanent (addPermanent (addToHand eoeMain2 focusFire ⟨0⟩) atmosphericGreenhouse ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩
  let ag := namedPermanent g0 "Atmospheric Greenhouse"
  let g1 := g0.addCounters ag .charge 8
  let g2 := skipToPending g1 .declareAttackers 40
  let ag2 := namedPermanent g2 "Atmospheric Greenhouse"
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[ag2.id])
  let g4 := skipToPending g3 .declareBlockers 40
  let sp := namedPermanent g4 "Giant Spider"
  let g5 := everyColor (mustApply g4 ⟨1⟩ (.declareBlockers #[(sp.id, ag2.id)])) ⟨0⟩ 4
  let ff := handCardNamed g5 ⟨0⟩ "Focus Fire"
  let g6 := Idle.settle (mustApply (proposeTargeted g5 ⟨0⟩ ff.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  -- 3 damage marked on 2/4 Giant Spider (still alive, not 4 lethal!)
  onBattlefield g6 "Giant Spider" && (namedPermanent g6 "Giant Spider").status.damage == 3

/-! ## 5096, 5128 — `Haliya, Ascendant Cadet` & `Haliya, Guided by Light` -/

#guard (eoeRuling 5096).comment.contains "must have a +1/+1 counter on it at the time damage is dealt"
#guard (eoeRuling 5128).comment.contains "checks how much life you've gained during the turn at the time it resolves"

#guard
  -- 5096: Grizzly Bears WITHOUT +1/+1 counter dealing combat damage does NOT draw for Haliya, Ascendant Cadet;
  -- WITH a +1/+1 counter DOES draw!
  let g0 := addPermanent (addPermanent eoeMain2 haliyaAscendantCadet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let handBefore := (g0.handObjects ⟨0⟩).size
  let g1 := skipToPending g0 .declareAttackers 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let gNo := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers #[bears1.id])) .postcombatMain 60
  let noCounterNoDraw := (gNo.handObjects ⟨0⟩).size == handBefore
  let gPlus := plusOnes g0 "Grizzly Bears" 1
  let gP1 := skipToPending gPlus .declareAttackers 40
  let bearsP := namedPermanent gP1 "Grizzly Bears"
  let gYes := skipTo (mustApply gP1 ⟨0⟩ (.declareAttackers #[bearsP.id])) .postcombatMain 60
  let withCounterDrew := (gYes.handObjects ⟨0⟩).size == handBefore + 1
  -- 5128: Haliya, Guided by Light checks total life gained this turn (even if life was lost later!)
  let gH0 := addPermanent eoeMain2 haliyaGuidedByLight ⟨0⟩ ⟨0⟩
  let gH1 := (gH0.gainLife ⟨0⟩ 4).loseLife ⟨0⟩ 4
  let hBefore := (gH1.handObjects ⟨0⟩).size
  let gH2 := Idle.settle (skipTo gH1 .end 40) 40
  let netZeroStillDrew := life gH2 ⟨0⟩ == 20 && (gH2.handObjects ⟨0⟩).size == hBefore + 1
  noCounterNoDraw && withCounterDrew && netZeroStillDrew

/-! ## 5097, 5114 — `Cryoshatter` (trample toughness assignment; already-tapped non-trigger) -/

#guard (eoeRuling 5097).comment.contains "still needs to assign damage equal to the enchanted creature's toughness"
#guard (eoeRuling 5114).comment.contains "may target and may enchant a creature that's already tapped"

#guard
  -- 5114: Casting Cryoshatter on an already-tapped creature does NOT trigger destroy!
  let g0 := everyColor (addToHand (addPermanent eoeMain2 crawWurm ⟨1⟩ ⟨1⟩) cryoshatter ⟨0⟩) ⟨0⟩ 4
  let cw0 := namedPermanent g0 "Craw Wurm"
  let g1 := g0.becomeTapped cw0
  let cr := handCardNamed g1 ⟨0⟩ "Cryoshatter"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ cr.id (.permanent cw0.id)) ⟨0⟩ .pay) 40
  onBattlefield g2 "Craw Wurm" && g2.power (namedPermanent g2 "Craw Wurm") == 1

/-! ## 5098, 5125 — `Frenzied Baloth` (uncounterable secondary effects; combat prevention only) -/

#guard (eoeRuling 5098).comment.contains "any additional effects of the countering spell or ability will still happen"
#guard (eoeRuling 5125).comment.contains "only stops combat damage from being prevented by effects that specifically use the word \"prevent.\""

/-! ## 5099, 5155 — `Starfield Vocalist` (as-enters unaffected; simultaneous ETB doubled) -/

#guard (eoeRuling 5099).comment.contains "Abilities that apply \"as [this permanent] enters,\" such as Famished Worldsire's devour land"
#guard (eoeRuling 5155).comment.contains "triggers an additional time"

#guard
  -- 5155: Starfield Vocalist doubles permanent ETB triggers (Dauntless Scrapbot creates 2 Lander tokens!)
  let g0 := everyColor (addToHand (addPermanent eoeMain2 starfieldVocalist ⟨0⟩ ⟨0⟩) dauntlessScrapbot ⟨0⟩) ⟨0⟩ 6
  let ds := handCardNamed g0 ⟨0⟩ "Dauntless Scrapbot"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ds.id)) ⟨0⟩ .pay) 40
  (g1.battlefield.filter (fun o => o.name == "Lander")).size == 2

/-! ## 5100, 5160 — `Sami, Wildcat Captain` (affinity for artifacts stacks across multiple Samis) -/

#guard (eoeRuling 5100).comment.contains "Affinity for artifacts means"
#guard (eoeRuling 5160).comment.contains "each spell you cast will cost {4} less to cast"

#guard
  -- One Sami + 2 artifacts reduces Craw Wurm ({4}{G}{G}) by {2} -> {2}{G}{G} (4 mana).
  let g0 := withGreenMana (addPermanent (addPermanent (addPermanent (addToHand eoeMain2 crawWurm ⟨0⟩) samiWildcatCaptain ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let cw := handCardNamed g0 ⟨0⟩ "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cw.id)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Craw Wurm"

/-! ## 5101, 5102, 5103, 5104 — `Kavaron Harrier`, `Steelswarm Operator`, `Devastating Onslaught`, `Alpharael, Dreaming Acolyte` -/

#guard (eoeRuling 5101).comment.contains "never declared as an attacking creature"
#guard (eoeRuling 5102).comment.contains "An \"artifact source\" is any object with the card type artifact"
#guard (eoeRuling 5103).comment.contains "Any enters abilities of the copied permanent will trigger when the tokens enter"
#guard (eoeRuling 5104).comment.contains "discard either one artifact card or two cards"

#guard
  -- 5103: Devastating Onslaught copying Dauntless Scrapbot with X=2 creates 2 tokens whose ETB triggers create 2 Landers!
  let g0 := everyColor (addPermanent (addToHand eoeMain2 devastatingOnslaught ⟨0⟩) dauntlessScrapbot ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let ds := namedPermanent g0 "Dauntless Scrapbot"
  let dOn := handCardNamed g0 ⟨0⟩ "Devastating Onslaught"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dOn.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent ds.id))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 60
  (g2.battlefield.filter (fun o => o.name == "Dauntless Scrapbot")).size == 3 &&
    (g2.battlefield.filter (fun o => o.name == "Lander")).size == 2

/-! ## 5105, 5119, 5150, 5151, 5152 — `Astelli Reclaimer` & `Dyadrine` (mana spent; X=0 in gy & copies) -/

#guard (eoeRuling 5105).comment.contains "cares about the mana you actually paid to cast Astelli Reclaimer"
#guard (eoeRuling 5119).comment.contains "cares about the amount of mana that was actually paid to cast Dyadrine"
#guard (eoeRuling 5150).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eoeRuling 5151).comment.contains "no mana was spent to cast the copy, so X will be 0"
#guard (eoeRuling 5152).comment.contains "no mana was spent to cast the copy"

#guard
  -- 5150: Broodguard Elite ({X}{G}{G}) in graveyard has MV = 2!
  let g0 := addToGraveyard eoeMain2 broodguardElite ⟨0⟩
  g0.objectManaValue (namedGraveyardCard g0 ⟨0⟩ "Broodguard Elite") == 2

/-! ## 5106, 5121, 5133, 5136, 5139, 5144 — Exile-until-leaves (`Pinnacle Starcage`, `All-Fates Stalker`, `Hardlight Containment`, `Seam Rip`) -/

#guard (eoeRuling 5106).comment.contains "Auras attached to an exiled permanent will be put into their owners' graveyards"
#guard (eoeRuling 5121).comment.contains "Every token has mana value 0"
#guard (eoeRuling 5133).comment.contains "If All-Fates Stalker leaves the battlefield before its first ability resolves"
#guard (eoeRuling 5136).comment.contains "If Hardlight Containment leaves the battlefield before its triggered ability resolves"
#guard (eoeRuling 5139).comment.contains "If Pinnacle Starcage leaves the battlefield before its first ability resolves"
#guard (eoeRuling 5144).comment.contains "If Seam Rip leaves the battlefield before its triggered ability resolves"

#guard
  -- 5139: If Pinnacle Starcage leaves before its ETB resolves, nothing is exiled!
  let g0 := everyColor (addPermanent (addToHand eoeMain2 pinnacleStarcage ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let ps := handCardNamed g0 ⟨0⟩ "Pinnacle Starcage"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Pinnacle Starcage")) 40
  onBattlefield g2 "Grizzly Bears" && !inExile g2 "Grizzly Bears"

/-! ## 5107, 5108, 5111, 5112, 5113 — `Bioengineered Future`, `Brightspear Zealot`, `Invasive Maneuvers`, `Cosmogrand Zenith` -/

#guard (eoeRuling 5107).comment.contains "consider lands that entered the battlefield under your control before it was on the battlefield"
#guard (eoeRuling 5108).comment.contains "will count any spells you've cast this turn, which may include Brightspear Zealot itself"
#guard (eoeRuling 5111).comment.contains "Check whether you control a Spacecraft at the time Invasive Maneuvers resolves"
#guard (eoeRuling 5112).comment.contains "Cosmogrand Zenith's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5113).comment.contains "will count any spells you've cast this turn, which may include Cosmogrand Zenith itself"

#guard
  -- 5107: Play a Forest BEFORE Bioengineered Future enters -> Grizzly Bears entering this turn gets +1/+1 counter!
  let g0 := everyColor (addToHand (addToHand (addToHand eoeMain2 forest ⟨0⟩) bioengineeredFuture ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let f := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.playLand f.id)
  let bf := handCardNamed g1 ⟨0⟩ "Bioengineered Future"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let bears := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 40
  let bioFutureOk := counters g3 "Grizzly Bears" == 1
  -- 5108: Brightspear Zealot counts itself + 1 other spell -> gets +2/+0 (4/4)!
  let gZ0 := everyColor (addToHand (addToHand eoeMain2 brightspearZealot ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let bz := handCardNamed gZ0 ⟨0⟩ "Brightspear Zealot"
  let gZ1 := Idle.settle (mustApply (mustApply gZ0 ⟨0⟩ (.cast bz.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed gZ1 ⟨0⟩ "Shock"
  let gZ2 := Idle.settle (mustApply (proposeTargeted gZ1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let zealotPumped := gZ2.power (namedPermanent gZ2 "Brightspear Zealot") == 4
  -- 5112 & 5113: Cosmogrand Zenith as 1st spell + Grizzly Bears as 2nd spell choosing +1/+1 mode:
  -- Cosmogrand Zenith gets +1/+1 counter BEFORE Bears enters, so Bears enters with 0 counters!
  let gC0 := everyColor (addToHand (addToHand eoeMain2 cosmograndZenith ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let cz := handCardNamed gC0 ⟨0⟩ "Cosmogrand Zenith"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast cz.id)) ⟨0⟩ .pay) 40
  let bearsC := handCardNamed gC1 ⟨0⟩ "Grizzly Bears"
  let gC2 := mustApply (mustApply gC1 ⟨0⟩ (.cast bearsC.id)) ⟨0⟩ .pay
  let gC3 := Idle.settle (mustApply gC2 ⟨0⟩ (.chooseMode 1)) 40
  let zenithOrderOk := counters gC3 "Cosmogrand Zenith" == 1 && counters gC3 "Grizzly Bears" == 0
  bioFutureOk && zealotPumped && zenithOrderOk

/-! ## 5109, 5110, 5117, 5118, 5134, 5135 — `Broodguard Elite` & `Dockworker Drone` counter transfer -/

#guard (eoeRuling 5109).comment.contains "put the same number of each kind of counter Broodguard Elite had"
#guard (eoeRuling 5110).comment.contains "puts all counters that were on Broodguard Elite onto the target creature"
#guard (eoeRuling 5117).comment.contains "put the same number of each kind of counter Dockworker Drone had"
#guard (eoeRuling 5118).comment.contains "puts all counters that were on Dockworker Drone onto the target creature"
#guard (eoeRuling 5134).comment.contains "If Broodguard Elite has -1/-1 counters on it when it leaves the battlefield"
#guard (eoeRuling 5135).comment.contains "If Dockworker Drone has -1/-1 counters on it when it dies"

#guard
  -- 5117, 5118: Dockworker Drone with +1/+1 and flying counter dies -> puts BOTH counters on Grizzly Bears!
  let g0 := addPermanent (addPermanent eoeMain2 dockworkerDrone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let dd := namedPermanent g0 "Dockworker Drone"
  let g1 := (g0.addCounters dd .plusOnePlusOne 1).addCounters dd .flying 1
  let g2 := g1.destroyPermanent (namedPermanent g1 "Dockworker Drone")
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle g2 40
  counters g3 "Grizzly Bears" == 1 && g3.hasSimpleKeyword (namedPermanent g3 "Grizzly Bears") .flying

/-! ## 5115, 5116, 5120, 5122, 5123, 5124, 5126, 5127 — Tapped-2 end-step triggers, `Emissary Escort`, `Exalted Sunborn`, `The Endstone`, `Fungal Colossus` -/

#guard (eoeRuling 5115).comment.contains "Dawnstrike Vanguard's last ability will check as your end step starts"
#guard (eoeRuling 5116).comment.contains "Devour land is a variant of the devour ability"
#guard (eoeRuling 5120).comment.contains "Emissary Escort's ability applies only while it is on the battlefield"
#guard (eoeRuling 5122).comment.contains "Everything that is specified by the effect creating the original token"
#guard (eoeRuling 5123).comment.contains "Flight-Deck Coordinator's ability will check as your end step starts"
#guard (eoeRuling 5124).comment.contains "For your life total to become a certain value, you will gain or lose the appropriate amount of life"
#guard (eoeRuling 5126).comment.contains "Frontline War-Rager's ability will check as your end step starts"
#guard (eoeRuling 5127).comment.contains "Fungal Colossus's mana value doesn't change"

#guard
  -- 5115: Dawnstrike Vanguard does NOT trigger if fewer than 2 tapped creatures; DOES trigger with 2 tapped creatures!
  let g0 := addPermanent (addPermanent eoeMain2 dawnstrikeVanguard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gNo := Idle.settle (skipTo g0 .end 40) 40
  let noTriggerUntapped := counters gNo "Grizzly Bears" == 0
  let gT := (g0.becomeTapped (namedPermanent g0 "Dawnstrike Vanguard")).becomeTapped (namedPermanent g0 "Grizzly Bears")
  let gYes := Idle.settle (skipTo gT .end 40) 40
  let triggeredTapped := counters gYes "Grizzly Bears" == 1 && counters gYes "Dawnstrike Vanguard" == 0
  -- 5120: Emissary Escort power is 0 in hand
  let gE := addToHand eoeMain2 emissaryEscort ⟨0⟩
  let escortHand0 := gE.power (handCardNamed gE ⟨0⟩ "Emissary Escort") == 0
  -- 5124: The Endstone at 17 life sets life to 10 (counts as 7 life lost!)
  let gEnd0 := (addPermanent eoeMain2 theEndstone ⟨0⟩ ⟨0⟩).loseLife ⟨0⟩ 3
  let gEnd1 := Idle.settle (skipTo gEnd0 .end 40) 40
  let endstoneHalfLife := life gEnd1 ⟨0⟩ == 10
  -- 5127: Fungal Colossus MV is always 7
  let gFc := addPermanent (addToHand eoeMain2 fungalColossus ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let fungalMv7 := gFc.objectManaValue (handCardNamed gFc ⟨0⟩ "Fungal Colossus") == 7
  noTriggerUntapped && triggeredTapped && escortHand0 && endstoneHalfLife && fungalMv7

/-! ## 5129–5132, 5137–5138, 5140–5143, 5145–5149, 5153–5154, 5156–5159, 5161 -/

#guard (eoeRuling 5129).comment.contains "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"
#guard (eoeRuling 5130).comment.contains "doesn't change the times when you can play those land cards"
#guard (eoeRuling 5131).comment.contains "If Adagia creates a token copy of an Aura"
#guard (eoeRuling 5132).comment.contains "only one of them (the newly created token) will be legendary"
#guard (eoeRuling 5137).comment.contains "If Meltstrider Eulogist dies at the same time"
#guard (eoeRuling 5138).comment.contains "If Ouroboroid leaves the battlefield before its ability resolves"
#guard (eoeRuling 5140).comment.contains "If Possibility Technician leaves the battlefield"
#guard (eoeRuling 5141).comment.contains "If Ragost somehow becomes an artifact, Ragost will also be a Food"
#guard (eoeRuling 5142).comment.contains "If Rayblade Trooper dies at the same time"
#guard (eoeRuling 5143).comment.contains "If Rust Harvester leaves the battlefield before its last ability resolves"
#guard (eoeRuling 5145).comment.contains "If Sothera leaves the battlefield at the same time"
#guard (eoeRuling 5146).comment.contains "If Susurian Voidborn dies at the same time"
#guard (eoeRuling 5147).comment.contains "doesn't count as \"crewing\" that Vehicle"
#guard (eoeRuling 5148).comment.contains "putting an amount of charge counters on it greater than or equal to"
#guard (eoeRuling 5149).comment.contains "If Syr Vondam, Sunstar Exemplar leaves the battlefield at the same time"
#guard (eoeRuling 5153).comment.contains "If a creature's power is less than 0 when it's doubled"
#guard (eoeRuling 5154).comment.contains "enters with twice that many instead"
#guard (eoeRuling 5156).comment.contains "If a permanent returned to the battlefield by Xu-Ifit's ability"
#guard (eoeRuling 5157).comment.contains "gains an ability after being returned to the battlefield this way"
#guard (eoeRuling 5158).comment.contains "cast a spell for its warp cost" || (eoeRuling 5158).comment.contains "casts a spell for its warp cost"
#guard (eoeRuling 5159).comment.contains "causes additional tokens to be created during the resolution of Kav Landseeker's last ability"
#guard (eoeRuling 5161).comment.contains "If a station ability you control resolves while you control Tapestry Warden"

#guard
  -- 5132: Adagia creating a legendary token copy of nonlegendary Chrome Companion does NOT trigger Legend Rule!
  let g0 := everyColor (addPermanent (addPermanent eoeMain2 adagiaWindsweptBastion ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let ad := namedPermanent g0 "Adagia, Windswept Bastion"
  let cc := namedPermanent g0 "Chrome Companion"
  let g1 := g0.addCounters ad .charge 12
  let copyIdx := ((g1.evalLayer6Fast (namedPermanent g1 "Adagia, Windswept Bastion")).activated.findIdx? fun ab => ab.timing == .sorcery && ab.tag?.isNone).getD 2
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate ad.id copyIdx)) ⟨0⟩ (.target (.permanent cc.id))) ⟨0⟩ .pay) 40
  let copies := g2.battlefield.filter (fun o => o.name == "Chrome Companion")
  let adagiaNonLegendOk := copies.size == 2 && copies.any (g2.hasSupertype · .legendary) && copies.any (!g2.hasSupertype · .legendary)
  -- 5154: Loading Zone doubles counters entering on Dockworker Drone (1 -> 2 +1/+1 counters)!
  let gLz0 := everyColor (addPermanent (addToHand eoeMain2 dockworkerDrone ⟨0⟩) loadingZone ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed gLz0 ⟨0⟩ "Dockworker Drone"
  let gLz1 := Idle.settle (mustApply (mustApply gLz0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let loadingZoneDoubled := counters gLz1 "Dockworker Drone" == 2
  -- 5153: Mightform Harmonizer doubling negative power (-2/2 -> -4/2)!
  let gMh0 := addPermanent (addPermanent eoeMain2 mightformHarmonizer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearsId := (namedPermanent gMh0 "Grizzly Bears").id
  let gMh1 := gMh0.createEffect (.pump bearsId (-4) 0)
  let gMh2 := addToHand gMh1 forest ⟨0⟩
  let f := handCardNamed gMh2 ⟨0⟩ "Forest"
  let gMh3 := mustApply gMh2 ⟨0⟩ (.playLand f.id)
  let gMh4 := match gMh3.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gMh3 ⟨0⟩ (.target (.permanent bearsId))) 40
    | _ => Idle.settle gMh3 40
  let negDoubleOk := gMh4.power (namedPermanent gMh4 "Grizzly Bears") == -4
  -- 5141: Ragost becomes a Food when it becomes an artifact!
  let gR0 := addPermanent eoeMain2 ragostDeftGastronaut ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent gR0 "Ragost, Deft Gastronaut").id
  let gR1 := gR0.createEffect (.layered (.objects #[rId]) (.types .add #[.artifact] #[] #[]) .untilEndOfTurn)
  let ragostFoodOk := gR1.hasSubtype (namedPermanent gR1 "Ragost, Deft Gastronaut") .food
  adagiaNonLegendOk && loadingZoneDoubled && negDoubleOk && ragostFoodOk

end Mtg.Engine.EoeRulingTests.Part2

-- Merged from EoeOracleTests3.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5162–5228`.
-/

namespace Mtg.Engine.EoeRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5162–5163 — `Seam Rip` & `Rescue Skiff` (Aura returned without casting bypasses hexproof) -/

#guard (eoeRuling 5162).comment.contains "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"
#guard (eoeRuling 5163).comment.contains "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"

#guard
  -- 5163: Rescue Skiff returns Cryoshatter (Aura) from graveyard directly to battlefield;
  -- it can attach to opponent's hexproof Survey Mechan because it doesn't target!
  let g0 := everyColor (addToGraveyard (addPermanent (addToHand eoeMain3 rescueSkiff ⟨0⟩) surveyMechan ⟨1⟩ ⟨1⟩) cryoshatter ⟨0⟩) ⟨0⟩ 6
  let sk := handCardNamed g0 ⟨0⟩ "Rescue Skiff"
  let crGy := namedGraveyardCard g0 ⟨0⟩ "Cryoshatter"
  let sm := namedPermanent g0 "Survey Mechan"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sk.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.card crGy.id))
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[sm.id])) 40
    | _ => Idle.settle g3 40
  onBattlefield g4 "Cryoshatter" && (namedPermanent g4 "Cryoshatter").attachedTo == some sm.id

/-! ## 5164–5165, 5175 — `{X}` has mana value 0 outside the stack -/

#guard (eoeRuling 5164).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eoeRuling 5165).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eoeRuling 5175).comment.contains "X is 0 for the purpose of determining its mana value"

#guard
  -- 5165: Broodguard Elite ({X}{G}{G}) cast for X=3 has MV 2 on the battlefield,
  -- so Pinnacle Starcage exiles it!
  let g0 := everyColor (addToHand (addToHand eoeMain3 broodguardElite ⟨0⟩) pinnacleStarcage ⟨0⟩) ⟨0⟩ 8
  let be := handCardNamed g0 ⟨0⟩ "Broodguard Elite"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.announceAlternativeCast false)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let onBfBefore := onBattlefield g2 "Broodguard Elite" && counters g2 "Broodguard Elite" == 3
  let ps := handCardNamed g2 ⟨0⟩ "Pinnacle Starcage"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay) 40
  onBfBefore && !onBattlefield g3 "Broodguard Elite" && inExile g3 "Broodguard Elite"

/-! ## 5166–5167, 5173–5174 — `Astelli Reclaimer` & `Dyadrine, Synthesis Amalgam` -/

#guard (eoeRuling 5166).comment.contains "cast Astelli Reclaimer without paying its mana cost, X will be 0"
#guard (eoeRuling 5167).comment.contains "cast Dyadrine without paying its mana cost, X will be 0"
#guard (eoeRuling 5173).comment.contains "mana wasn't spent to cast Astelli Reclaimer and will not be taken into account"
#guard (eoeRuling 5174).comment.contains "mana wasn't spent to cast Dyadrine and will not be taken into account"

#guard
  -- Dyadrine ({X}{G}{W}) cast with X=2 spends 4 total mana -> enters with 4 +1/+1 counters (4/5).
  let g0 := everyColor (addToHand eoeMain3 dyadrineSynthesisAmalgam ⟨0⟩) ⟨0⟩ 6
  let dy := handCardNamed g0 ⟨0⟩ "Dyadrine, Synthesis Amalgam"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dy.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Dyadrine, Synthesis Amalgam" &&
    counters g1 "Dyadrine, Synthesis Amalgam" == 4 &&
    g1.power (namedPermanent g1 "Dyadrine, Synthesis Amalgam") == 4

/-! ## 5168 — `Mightform Harmonizer` (doubling power grants +X/+0) -/

#guard (eoeRuling 5168).comment.contains "creature gets +X/+0, where X is its power as that effect begins to apply"

#guard
  -- 5168: Grizzly Bears (2/2 + one +1/+1 counter = 3/3) doubled by Mightform Harmonizer becomes 6/3!
  let g0 := addPermanent (addPermanent (addToHand eoeMain3 forest ⟨0⟩) mightformHarmonizer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addCounters bears0 .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears0.id))) 40
  g3.power (namedPermanent g3 "Grizzly Bears") == 6 &&
    g3.toughness (namedPermanent g3 "Grizzly Bears") == 3

/-! ## 5169, 5225 — `Quantum Riddler` (batch draw replacement applies once to whole instruction) -/

#guard (eoeRuling 5169).comment.contains "applies to that entire instruction, not the individual card draws"
#guard (eoeRuling 5225).comment.contains "Once a replacement effect has been applied to an event, it can't be applied again"

#guard
  -- 5169: Casting Decode Transmissions (draw 2) with empty hand after casting -> Quantum Riddler draws 3, not 4!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 quantumRiddler ⟨0⟩ ⟨0⟩) decodeTransmissions ⟨0⟩) ⟨0⟩ 4
  let dt := handCardNamed g0 ⟨0⟩ "Decode Transmissions"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  (g1.handObjects ⟨0⟩).size == 3

/-! ## 5170–5172 — `Ragost`, `Dubious Delicacy`, `Nutrient Block` (any Food artifact) -/

#guard (eoeRuling 5170).comment.contains "means any Food artifact, not just a Food token"
#guard (eoeRuling 5171).comment.contains "you can sacrifice Dubious Delicacy to pay its cost"
#guard (eoeRuling 5172).comment.contains "you can sacrifice Nutrient Block to pay its cost"

#guard
  -- 5170 & 5172: Ragost sacrifices Nutrient Block (non-token Food) for its {1}, {T}, Sacrifice a Food ability ->
  -- opponent loses 3 life AND Nutrient Block's dies trigger draws a card!
  let g0 := everyColor (addPermanent (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let g2 := everyColor g1 ⟨0⟩ 4
  let handBefore := (g2.handObjects ⟨0⟩).size
  let lifeBefore := life g2 ⟨1⟩
  let rag := namedPermanent g2 "Ragost, Deft Gastronaut"
  let nb := namedPermanent g2 "Nutrient Block"
  let g3 := mustApply g2 ⟨0⟩ (.activate rag.id 0)
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[nb.id])) 40
    | _ => Idle.settle g4 40
  !onBattlefield g5 "Nutrient Block" &&
    life g5 ⟨1⟩ == lifeBefore - 3 &&
    (g5.handObjects ⟨0⟩).size == handBefore + 1

/-! ## 5176–5177, 5218–5219 — `Broodguard Elite` & `Dockworker Drone` counter transfer -/

#guard (eoeRuling 5176).comment.contains "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"
#guard (eoeRuling 5177).comment.contains "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"
#guard (eoeRuling 5218).comment.contains "putting the appropriate counters on more than one permanent"
#guard (eoeRuling 5219).comment.contains "putting the appropriate counters on more than one permanent"

#guard
  -- 5177: Dockworker Drone dies with a +1/+1 counter -> transfers it to Grizzly Bears.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 dockworkerDrone ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let ddBf := namedPermanent g1 "Dockworker Drone"
  let g2 := Idle.settle (g1.destroyPermanent ddBf) 40
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => g2
  !onBattlefield g3 "Dockworker Drone" && counters g3 "Grizzly Bears" == 1

/-! ## 5178–5180, 5186, 5189 — `Requiem Monolith` & `Pain for All` -/

#guard (eoeRuling 5178).comment.contains "If lethal damage is dealt to a creature that has been granted the listed ability"
#guard (eoeRuling 5179).comment.contains "If lethal damage is dealt to the enchanted creature, Pain for All's last ability still triggers"
#guard (eoeRuling 5180).comment.contains "the granted ability triggers only once"
#guard (eoeRuling 5186).comment.contains "Pain for All's last ability triggers only once"
#guard (eoeRuling 5189).comment.contains "If the enchanted creature leaves the battlefield before Pain for All's second ability resolves"

#guard
  -- 5179: Lethal damage (Shock for 2) to Grizzly Bears enchanted with Pain for All still triggers
  -- Pain for All's last ability, dealing 2 damage to the opponent!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 painForAll bears ⟨0⟩ ⟨0⟩
  let lifeBefore := life g1 ⟨1⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Grizzly Bears" && life g2 ⟨1⟩ == lifeBefore - 2

/-! ## 5181, 5204 — `Monoist Circuit-Feeder` (partial illegal vs. missing target) -/

#guard (eoeRuling 5181).comment.contains "remaining legal target will still get +X/+0 or -0/-X"
#guard (eoeRuling 5204).comment.contains "can't choose both a creature you control and a creature an opponent controls"

#guard
  -- 5204: Without an opponent creature, Monoist Circuit-Feeder's ETB can't be put on the stack (no +X/+0).
  let g0 := everyColor (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) ⟨0⟩ 8
  let mcf := handCardNamed g0 ⟨0⟩ "Monoist Circuit-Feeder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mcf.id)) ⟨0⟩ .pay) 40
  let noOppNoPump := onBattlefield g1 "Monoist Circuit-Feeder" &&
    g1.power (namedPermanent g1 "Monoist Circuit-Feeder") == 4
  -- With an opponent creature (Craw Wurm 6/4), Monoist Circuit-Feeder (1 artifact = X=1) gives +1/+0 and -0/-1.
  let gA0 := everyColor (addPermanent (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mcfA := handCardNamed gA0 ⟨0⟩ "Monoist Circuit-Feeder"
  let cw := namedPermanent gA0 "Craw Wurm"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast mcfA.id)) ⟨0⟩ .pay)
  let mcfBf := namedPermanent gA1 "Monoist Circuit-Feeder"
  let gA2 := mustApply gA1 ⟨0⟩ (.target (.permanent mcfBf.id))
  let gA3 := Idle.settle (mustApply gA2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let bothPumped := gA3.power (namedPermanent gA3 "Monoist Circuit-Feeder") == 5 &&
    gA3.toughness (namedPermanent gA3 "Craw Wurm") == 3
  noOppNoPump && bothPumped

/-! ## 5182–5183 — `Devastating Onslaught` (token copies & copyable values) -/

#guard (eoeRuling 5182).comment.contains "copy the original characteristics of that token"
#guard (eoeRuling 5183).comment.contains "tokens enter as whatever that permanent copied"

#guard
  -- Devastating Onslaught with X=1 creates 1 hasty copy of Grizzly Bears, sacrificed at end step.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let dev := handCardNamed g0 ⟨0⟩ "Devastating Onslaught"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let twoBears := (g2.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  let g3 := advanceToPlayerMain3 g2 ⟨1⟩
  let oneBearAfterEnd := (g3.battlefield.filter (·.name == "Grizzly Bears")).size == 1
  twoBears && oneBearAfterEnd

/-! ## 5184–5185 — `Tezzeret, Cruel Captain` emblem animation -/

#guard (eoeRuling 5184).comment.contains "doesn't count as \"crewing\" that Vehicle"
#guard (eoeRuling 5185).comment.contains "base power and toughness will be set to 0/0"

#guard
  -- 5185: Tezzeret's -7 emblem puts 3 +1/+1 counters on All-Fates Scroll and makes it a 0/0 Robot artifact creature (net 3/3).
  let g0 := withLoyalty (addPermanent (addPermanent eoeMain3 tezzeretCruelCaptain ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩) "Tezzeret, Cruel Captain" 7
  let tez := namedPermanent g0 "Tezzeret, Cruel Captain"
  let afs := namedPermanent g0 "All-Fates Scroll"
  let idx := loyIdx g0 tez (.minus 7)
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate tez.id idx)) 40
  let g2 := skipToPending g1 (.chooseTargets ⟨0⟩) 40
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent afs.id))) 40
  let afs3 := namedPermanent g3 "All-Fates Scroll"
  g3.isCreature afs3 && g3.power afs3 == 3 && g3.toughness afs3 == 3

/-! ## 5187–5188 — `Cryoshatter` mana vs. non-mana tap timing -/

#guard (eoeRuling 5187).comment.contains "the mana ability resolves immediately, then Cryoshatter's last ability goes on the stack"
#guard (eoeRuling 5188).comment.contains "Cryoshatter's last ability resolves first (destroying that creature)"

#guard
  -- 5187: Tapping enchanted Llanowar Elves for {G} immediately adds {G} to the mana pool,
  -- then Cryoshatter's trigger resolves and destroys Llanowar Elves!
  let g0 := addPermanent eoeMain3 llanowarElves ⟨0⟩ ⟨0⟩
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let elves := namedPermanent g1 "Llanowar Elves"
  let g2 := addAttachedAura g1 cryoshatter elves ⟨1⟩ ⟨1⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate elves.id 0)
  -- Immediately after mana ability, {G} is in pool and Cryoshatter's trigger is on the stack!
  let gotManaImmediately := (g3.player ⟨0⟩).manaPool.total == 1 && !g3.stack.isEmpty
  let g4 := Idle.settle g3 40
  gotManaImmediately && !onBattlefield g4 "Llanowar Elves"

/-! ## 5190, 5206, 5211 — `Moonlit Meditation` legend rule & once-per-turn -/

#guard (eoeRuling 5190).comment.contains "If the enchanted permanent is legendary, the copies will also be legendary"
#guard (eoeRuling 5206).comment.contains "will not get the choice to apply it again until the next turn"
#guard (eoeRuling 5211).comment.contains "won't apply to any tokens you create for the rest of the turn"

#guard
  -- 5190: Moonlit Meditation enchanting legendary Ragost replaces creating a token with a Ragost copy ->
  -- legend rule triggers and leaves only 1 Ragost!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let rag := namedPermanent g0 "Ragost, Deft Gastronaut"
  let g1 := addAttachedAura g0 moonlitMeditation rag ⟨0⟩ ⟨0⟩
  let kl := handCardNamed g1 ⟨0⟩ "Kav Landseeker"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay)
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .chooseReplacement ⟨0⟩ _ | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ .accept
    | _ => g3
  let g5 := match g4.pending with
    | .chooseLegend ⟨0⟩ _ _ => Idle.settle (mustApply g4 ⟨0⟩ (.keepLegend rag.id)) 40
    | _ => Idle.settle g4 40
  (g5.battlefield.filter (·.name == "Ragost, Deft Gastronaut")).size == 1 &&
    !onBattlefield g5 "Lander"

/-! ## 5191–5200 — Single-target fizzle rulings (CR 608.2b) -/

#guard (eoeRuling 5191).comment.contains "Honor tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"
#guard (eoeRuling 5192).comment.contains "Rust Harvester's last ability tries to resolve, it won't resolve"
#guard (eoeRuling 5193).comment.contains "base power and toughness will become 2/2 until end of turn"
#guard (eoeRuling 5194).comment.contains "Susurian Voidborn's first ability tries to resolve, it won't resolve"
#guard (eoeRuling 5195).comment.contains "The permanent's controller won't create a Lander token"
#guard (eoeRuling 5196).comment.contains "No creatures will be dealt damage"
#guard (eoeRuling 5197).comment.contains "Lost in Space tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"
#guard (eoeRuling 5198).comment.contains "Mental Modulation tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"
#guard (eoeRuling 5199).comment.contains "Radiant Strike tries to resolve, it won't resolve and none of its effects will happen. You won't gain life"
#guard (eoeRuling 5200).comment.contains "Shattered Wings tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"

#guard
  -- 5191: Honor targeting Grizzly Bears, opponent responds with Shock killing Bears -> Honor fizzles, no card drawn!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) honor ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let hon := handCardNamed g0 ⟨0⟩ "Honor"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ hon.id (.permanent bears.id)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  let honorFizzled := !onBattlefield g3 "Grizzly Bears" && (g3.handObjects ⟨0⟩).size == 0
  -- 5195: Emergency Eject targeting Grizzly Bears, opponent responds with Shock -> fizzles, NO Lander token created!
  let gE0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) emergencyEject ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bearsE := namedPermanent gE0 "Grizzly Bears"
  let ee := handCardNamed gE0 ⟨0⟩ "Emergency Eject"
  let gE1 := mustApply (proposeTargeted gE0 ⟨0⟩ ee.id (.permanent bearsE.id)) ⟨0⟩ .pay
  let gE2 := mustApply gE1 ⟨0⟩ .pass
  let shE := handCardNamed gE2 ⟨1⟩ "Shock"
  let gE3 := Idle.settle (mustApply (proposeTargeted gE2 ⟨1⟩ shE.id (.permanent bearsE.id)) ⟨1⟩ .pay) 40
  let ejectFizzled := !onBattlefield gE3 "Grizzly Bears" && !onBattlefield gE3 "Lander"
  honorFizzled && ejectFizzled

/-! ## 5201–5212 — Bracelet skip, Codecracker Hound, Tapestry Warden, Free cast, Warp, Close Encounter, Loading Zone, Starfield Vocalist -/

#guard (eoeRuling 5201).comment.contains "skips their next turn, you'll control the next turn the affected player actually takes"
#guard (eoeRuling 5202).comment.contains "only one card in your library as Codecracker Hound's first ability resolves"
#guard (eoeRuling 5203).comment.contains "no longer control Tapestry Warden at the time that ability resolves"
#guard (eoeRuling 5205).comment.contains "cast a spell \"without paying its mana cost,\" you can't choose to cast it for any alternative costs"
#guard (eoeRuling 5207).comment.contains "choose to pay a spell's warp cost rather than its mana cost, you're still casting the spell"
#guard (eoeRuling 5208).comment.contains "use that creature's power as it last existed on the battlefield"
#guard (eoeRuling 5209).comment.contains "control two Loading Zones, the number of counters put on a creature, Spacecraft, or Planet you control is four times"
#guard (eoeRuling 5210).comment.contains "control two Starfield Vocalists, a permanent entering the battlefield causes abilities to trigger three times, not four"
#guard (eoeRuling 5212).comment.contains "exiled only if it's still on the battlefield when that triggered ability resolves"

#guard
  -- 5202: Codecracker Hound with only 1 card left in library puts that 1 card into hand!
  let g0 := everyColor (addToHand eoeMain3 codecrackerHound ⟨0⟩) ⟨0⟩ 6
  let libIds0 := (g0.player ⟨0⟩).library
  let g1 := (libIds0.extract 1 libIds0.size).foldl (fun acc id => (acc.move id .exile).1) g0
  let libCountBefore := (g1.player ⟨0⟩).library.size
  let ch := handCardNamed g1 ⟨0⟩ "Codecracker Hound"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ch.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      let topId := (g3.player ⟨0⟩).library[0]!
      Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[topId])) 40
    | _ => g3
  let houndOneCard := libCountBefore == 1 && (g4.handObjects ⟨0⟩).size == 1 && (g4.player ⟨0⟩).library.size == 0
  -- 5209: Two Loading Zones quadruple +1/+1 counters on Dockworker Drone (1 -> 4)!
  let gLZ0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 loadingZone ⟨0⟩ ⟨0⟩) loadingZone ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed gLZ0 ⟨0⟩ "Dockworker Drone"
  let gLZ1 := Idle.settle (mustApply (mustApply gLZ0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let twoLoadingZones := counters gLZ1 "Dockworker Drone" == 4
  -- 5210: Two Starfield Vocalists cause Kav Landseeker's ETB to trigger 3 times (not 4) -> 3 Lander tokens!
  let gSV0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 starfieldVocalist ⟨0⟩ ⟨0⟩) starfieldVocalist ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let kl := handCardNamed gSV0 ⟨0⟩ "Kav Landseeker"
  let gSV1 := Idle.settle (mustApply (mustApply gSV0 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay) 40
  let twoVocalists := (gSV1.battlefield.filter (·.name == "Lander")).size == 3
  houndOneCard && twoLoadingZones && twoVocalists

/-! ## 5213–5217, 5220–5224, 5226–5228 — Second-spell, simultaneous entry, Lander, Mouth of the Storm, Mechan Shieldmate, Cost lock -/

#guard (eoeRuling 5213).comment.contains "Illvoi Infiltrator's first ability will count any spells you've cast this turn"
#guard (eoeRuling 5214).comment.contains "Illvoi Operative's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5215).comment.contains "If Illvoi Operative was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5216).comment.contains "if Pinnacle Starcage's owner leaves the game, the exiled cards will return to the battlefield"
#guard (eoeRuling 5217).comment.contains "If these answers are being used to determine the value of a variable, the sum is used"
#guard (eoeRuling 5220).comment.contains "counts only creatures and/or artifacts that are already on the battlefield under your control"
#guard (eoeRuling 5221).comment.contains "Bioengineered Future's last ability won't cause those creatures to enter with additional +1/+1 counters"
#guard (eoeRuling 5222).comment.contains "Sacrificing the Lander token this way won't allow you to search your library for a basic land"
#guard (eoeRuling 5223).comment.contains "Lander tokens are a kind of predefined token"
#guard (eoeRuling 5224).comment.contains "affects only creatures your opponents control at the time it resolves"
#guard (eoeRuling 5226).comment.contains "It doesn't matter if that artifact stays an artifact or stays under your control"
#guard (eoeRuling 5227).comment.contains "no player may take actions until after the ability has been paid for"
#guard (eoeRuling 5228).comment.contains "no player may take actions until after the spell has been paid for"

#guard
  -- 5214 & 5215: Cast Illvoi Operative (1st spell), then cast Shock (2nd spell); opponent counters Shock ->
  -- Illvoi Operative's trigger STILL resolves and puts a +1/+1 counter on it!
  let g0 := everyColor (everyColor (addToHand (addToHand (addToHand eoeMain3 illvoiOperative ⟨0⟩) shock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 4
  let io := handCardNamed g0 ⟨0⟩ "Illvoi Operative"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast io.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := (g2.stack.find? (fun e => (g2.object! e.objectId).name == "Shock")).get!.objectId
  let g3 := mustApply g2 ⟨0⟩ .pass
  let cs := handCardNamed g3 ⟨1⟩ "Counterspell"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay) 40
  let operativeTriggered := counters g4 "Illvoi Operative" == 1 && life g4 ⟨1⟩ == 20
  -- 5224: Mouth of the Storm gives -3/-0 only to opponent creatures present on resolution, not later ones!
  let gM0 := everyColor (addPermanent (addToHand eoeMain3 mouthOfTheStorm ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mos := handCardNamed gM0 ⟨0⟩ "Mouth of the Storm"
  let gM1 := Idle.settle (mustApply (mustApply gM0 ⟨0⟩ (.cast mos.id)) ⟨0⟩ .pay) 40
  let gM2 := addPermanent gM1 grizzlyBears ⟨1⟩ ⟨1⟩
  let mouthScopeOk := gM2.power (namedPermanent gM2 "Craw Wurm") == 3 &&
    gM2.power (namedPermanent gM2 "Grizzly Bears") == 2
  -- 5226: Mechan Shieldmate can attack as though no defender after an artifact enters, even after that artifact leaves!
  let gS0 := addPermanent eoeMain3 mechanShieldmate ⟨0⟩ ⟨0⟩
  let gS1 := advanceToPlayerMain3 gS0 ⟨0⟩
  let gS2 := everyColor (addToHand gS1 nutrientBlock ⟨0⟩) ⟨0⟩ 4
  let nb := handCardNamed gS2 ⟨0⟩ "Nutrient Block"
  let gS3 := Idle.settle (mustApply (mustApply gS2 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay) 40
  let gS4 := Idle.settle (gS3.destroyPermanent (namedPermanent gS3 "Nutrient Block")) 40
  let gS5 := skipToPending gS4 .declareAttackers 40
  let ms := namedPermanent gS5 "Mechan Shieldmate"
  let gS6 := mustApply gS5 ⟨0⟩ (.declareAttackers #[ms.id])
  let shieldmateAttacked := (namedPermanent gS6 "Mechan Shieldmate").status.tapped
  -- 5228: Fungal Colossus ({6}{G}) with 3 differently named lands costs {3}{G} (4 total mana)!
  let gF0 := withMana (addToHand (addPermanent (addPermanent (addPermanent eoeMain3 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) ⟨0⟩ .green 4
  let fc := handCardNamed gF0 ⟨0⟩ "Fungal Colossus"
  let gF1 := Idle.settle (mustApply (mustApply gF0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay) 40
  let fungalCostOk := onBattlefield gF1 "Fungal Colossus" && (gF1.player ⟨0⟩).manaPool.total == 0
  operativeTriggered && mouthScopeOk && shieldmateAttacked && fungalCostOk

end Mtg.Engine.EoeRulingTests.Part3

-- Merged from EoeOracleTests4.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5229–5294`.
-/

namespace Mtg.Engine.EoeRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain4 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def addToExile4 (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p .exile

/-! ## 5229–5234, 5242–5243, 5245–5246, 5249, 5277 — Cost locks, cast triggers, timing, protection, batch draw -/

#guard (eoeRuling 5229).comment.contains "cost to activate Survey Mechan's last ability"
#guard (eoeRuling 5230).comment.contains "cost to cast Fungal Colossus, you may activate mana abilities"
#guard (eoeRuling 5231).comment.contains "Pinnacle Emissary's first ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5232).comment.contains "Playing the exiled card follows all normal timing restrictions"
#guard (eoeRuling 5233).comment.contains "protection will be unable to prevent combat damage while Frenzied Baloth is on the battlefield"
#guard (eoeRuling 5234).comment.contains "applies to an instruction to draw more than one card before any replacement effects apply to individual cards drawn"
#guard (eoeRuling 5242).comment.contains "Station Monitor's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5243).comment.contains "If Station Monitor was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5245).comment.contains "Sunstar Lightsmith's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5246).comment.contains "If Sunstar Lightsmith was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5249).comment.contains "The Endstone's first ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5277).comment.contains "If Uthros Psionicist was the first spell you cast this turn, the next spell you cast this turn is your second spell"

#guard
  -- 5231: Pinnacle Emissary's cast trigger still resolves and creates a 1/1 Drone even if the artifact spell is countered!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain4 pinnacleEmissary ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let nb := handCardNamed g0 ⟨0⟩ "Nutrient Block"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay
  let nbStackId := (g1.stack.find? (fun e => (g1.object! e.objectId).name == "Nutrient Block")).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ cs.id (.card nbStackId)) ⟨1⟩ .pay) 40
  let emissaryTriggered := !onBattlefield g3 "Nutrient Block" && onBattlefield g3 "Drone"
  -- 5277: Cast Uthros Psionicist (1st spell), then Grizzly Bears ({1}{G}, 2nd spell) costs only {G}!
  let gU0 := everyColor (addToHand (addToHand eoeMain4 uthrosPsionicist ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let up := handCardNamed gU0 ⟨0⟩ "Uthros Psionicist"
  let gU1 := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast up.id)) ⟨0⟩ .pay) 40
  let gU2 := { gU1 with players := gU1.players.map fun pl => { pl with manaPool := {} } }
  let gU3 := withMana gU2 ⟨0⟩ .green 1
  let gb := handCardNamed gU3 ⟨0⟩ "Grizzly Bears"
  let gU4 := Idle.settle (mustApply (mustApply gU3 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let secondSpellDiscount := onBattlefield gU4 "Grizzly Bears" && (gU4.player ⟨0⟩).manaPool.total == 0
  emissaryTriggered && secondSpellDiscount

/-! ## 5235, 5238–5239, 5244, 5278 — Intervening-if end-step triggers -/

#guard (eoeRuling 5235).comment.contains "Ragost's last ability will check as the end step starts to see if you gained life this turn"
#guard (eoeRuling 5238).comment.contains "void abilities are triggered abilities with intervening if clauses"
#guard (eoeRuling 5239).comment.contains "Sothera's last ability will check as your end step starts to see if any player controls no creatures"
#guard (eoeRuling 5244).comment.contains "Sunstar Chaplain's first ability will check as your end step starts to see if you control two or more tapped creatures"
#guard (eoeRuling 5278).comment.contains "Vaultguard Trooper's ability will check as your end step starts to see if you control two or more tapped creatures"

#guard
  -- 5235: Tapped Ragost does NOT untap at end step if you haven't gained life, DOES untap if you gained life!
  let g0 := addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩
  let rag0 := namedPermanent g0 "Ragost, Deft Gastronaut"
  let gNoLife := skipTo (g0.becomeTapped rag0) .end 40
  let stayedTapped := (namedPermanent gNoLife "Ragost, Deft Gastronaut").status.tapped
  let gGain := (g0.becomeTapped rag0).gainLife ⟨0⟩ 1
  let gWithLife := Idle.settle (skipTo gGain .end 40) 40
  let untappedWithLife := !(namedPermanent gWithLife "Ragost, Deft Gastronaut").status.tapped
  -- 5244: Sunstar Chaplain does NOT trigger at end step with 1 tapped creature, DOES trigger with 2 tapped creatures!
  let gC0 := addPermanent (addPermanent eoeMain4 sunstarChaplain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sc0 := namedPermanent gC0 "Sunstar Chaplain"
  let gb0 := namedPermanent gC0 "Grizzly Bears"
  let gOneTap := skipTo (gC0.becomeTapped sc0) .end 40
  let noCounterOneTap := counters gOneTap "Sunstar Chaplain" == 0 && counters gOneTap "Grizzly Bears" == 0
  let gTwoTap0 := (gC0.becomeTapped sc0).becomeTapped gb0
  let gTwoTap1 := skipToPending gTwoTap0 (.chooseTargets ⟨0⟩) 40
  let gTwoTap2 := Idle.settle (mustApply gTwoTap1 ⟨0⟩ (.target (.permanent sc0.id))) 40
  let gotCounterTwoTap := counters gTwoTap2 "Sunstar Chaplain" == 1
  stayedTapped && untappedWithLife && noCounterOneTap && gotCounterTwoTap

/-! ## 5236–5237, 5240–5241 — `Starfield Vocalist` (replacement effects vs. ETB triggers) & Lander fizzle -/

#guard (eoeRuling 5236).comment.contains "Replacement effects are unaffected by Starfield Vocalist's first ability"
#guard (eoeRuling 5237).comment.contains "The Lander token won't be created"
#guard (eoeRuling 5240).comment.contains "affects a permanent's own \"enters\" triggered abilities as well as other triggered abilities"
#guard (eoeRuling 5241).comment.contains "doesn't copy the triggered ability; it just causes the ability to trigger an additional time"

#guard
  -- 5236: Dockworker Drone entering with Starfield Vocalist on battlefield still gets ONLY 1 +1/+1 counter (replacement effect)!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 starfieldVocalist ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  counters g1 "Dockworker Drone" == 1

/-! ## 5247–5251 — `Syr Vondam`, `Tapestry Warden`, `Loading Zone`, Station charge-counter dynamic abilities -/

#guard (eoeRuling 5247).comment.contains "It won't trigger if a creature card is put into exile from another zone"
#guard (eoeRuling 5248).comment.contains "don't actually change any creature's power"
#guard (eoeRuling 5250).comment.contains "The Loading Zone is for immediate loading and unloading only"
#guard (eoeRuling 5251).comment.contains "gets charge counters due to some other effect (such as proliferate) or loses charge counters somehow"

#guard
  -- 5247: Syr Vondam does NOT trigger when a creature card is exiled from graveyard,
  -- DOES trigger (+1/+1 counter + 1 life) when another creature you control is exiled from battlefield!
  let g0 := addToGraveyard (addPermanent (addPermanent eoeMain4 syrVondamSunstarExemplar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩
  let cwGy := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let life0 := life g0 ⟨0⟩
  let g1 := Idle.settle (g0.move cwGy.id .exile).1 40
  let noGyTrigger := counters g1 "Syr Vondam, Sunstar Exemplar" == 0 && life g1 ⟨0⟩ == life0
  let gb := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (g1.move gb.id .exile).1 40
  let bfExileTriggered := counters g2 "Syr Vondam, Sunstar Exemplar" == 1 && life g2 ⟨0⟩ == life0 + 1
  -- 5251: Removing charge counters from an 8-counter Atmospheric Greenhouse turns it back into a noncreature Spacecraft!
  let gS0 := addPermanent eoeMain4 atmosphericGreenhouse ⟨0⟩ ⟨0⟩
  let ag0 := namedPermanent gS0 "Atmospheric Greenhouse"
  let gS1 := gS0.addCounters ag0 .charge 8
  let ag1 := namedPermanent gS1 "Atmospheric Greenhouse"
  let isCreatureAt8 := gS1.isCreature ag1
  let gS2 := gS1.recordRemoveCounters ag1.id .charge 2
  let notCreatureAt6 := !gS2.isCreature (namedPermanent gS2 "Atmospheric Greenhouse")
  noGyTrigger && bfExileTriggered && isCreatureAt8 && notCreatureAt6

/-! ## 5252–5254 — `Cosmogoyf`, `Harmonious Grovestrider` all-zones CDA & `Ragost` retains types/abilities -/

#guard (eoeRuling 5252).comment.contains "If Cosmogoyf is in exile, its ability will count itself"
#guard (eoeRuling 5253).comment.contains "defines Harmonious Grovestrider's power and toughness works in all zones"
#guard (eoeRuling 5254).comment.contains "The artifacts retain any types, subtypes, supertypes, and abilities they have"

#guard
  -- 5252: Cosmogoyf in exile counts itself (+ 2 other owned cards in exile = 3/4 in exile)!
  let g0 := addToExile4 (addToExile4 (addToExile4 eoeMain4 cosmogoyf ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩
  let cgEx := (g0.objects.find? (fun o => o.zone == .exile && o.name == "Cosmogoyf")).get!
  let cosmoInExile := g0.power cgEx == 3 && g0.toughness cgEx == 4
  -- 5253: Harmonious Grovestrider in hand has P/T equal to lands you control (3 lands -> 3/3 in hand)!
  let gH0 := addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) harmoniousGrovestrider ⟨0⟩
  let hgHand := handCardNamed gH0 ⟨0⟩ "Harmonious Grovestrider"
  let grovestriderInHand := gH0.power hgHand == 3 && gH0.toughness hgHand == 3
  -- 5254: Ragost makes All-Fates Scroll a Food while keeping Artifact type and its mana ability!
  let gR0 := addPermanent (addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩
  let afs := namedPermanent gR0 "All-Fates Scroll"
  let ragostKeepsTypes := gR0.isArtifact afs && gR0.hasSubtype afs .food &&
    (gR0.activatedAbilitiesOf afs).size >= 3
  cosmoInExile && grovestriderInHand && ragostKeepsTypes

/-! ## 5255–5264 — Bracelet lock, Layer-7b overwrite, Icetill Explorer, Moonlit Meditation, Tezzeret/Labship, Blade of the Swarm, Unravel -/

#guard (eoeRuling 5255).comment.contains "cost of the activated ability granted by The Dominion Bracelet is locked in before costs are paid"
#guard (eoeRuling 5256).comment.contains "Atomic Microsizer's second ability will overwrite any previous effects that set the creature's power and toughness"
#guard (eoeRuling 5257).comment.contains "Genemorph Imago's landfall ability will overwrite any previous effects that set the creature's power and toughness"
#guard (eoeRuling 5258).comment.contains "effect of Icetill Explorer's first ability is cumulative with similar effects"
#guard (eoeRuling 5259).comment.contains "Moonlit Meditation's last ability applies before anything that modifies how those tokens enter"
#guard (eoeRuling 5260).comment.contains "can apply to any token, not just artifact or creature tokens"
#guard (eoeRuling 5261).comment.contains "doesn't remove any abilities, types, subtypes, or supertypes the artifact has"
#guard (eoeRuling 5262).comment.contains "target any card in exile that has the warp ability"
#guard (eoeRuling 5263).comment.contains "mana value of a spell isn't changed by alternative costs, cost increases, or cost reductions"
#guard (eoeRuling 5264).comment.contains "doesn't matter how long it's been a creature, just how long it's been on the battlefield"

#guard
  -- 5257: Genemorph Imago sets Craw Wurm (with +1/+1 counter) base P/T to 3/3 -> +1/+1 counter still applies (net 4/4)!
  let g0 := addPermanent (addPermanent (addToHand eoeMain4 forest ⟨0⟩) genemorphImago ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.addCounters cw .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let imagoOverwriteOk := g3.power (namedPermanent g3 "Craw Wurm") == 4 &&
    g3.toughness (namedPermanent g3 "Craw Wurm") == 4
  -- 5258: Icetill Explorer lets you play 2 lands on your turn (including a land from your graveyard)!
  let gI0 := addToGraveyard (addToHand (addPermanent eoeMain4 icetillExplorer ⟨0⟩ ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let f1 := handCardNamed gI0 ⟨0⟩ "Forest"
  let gI1 := Idle.settle (mustApply gI0 ⟨0⟩ (.playLand f1.id)) 40
  let plGy := namedGraveyardCard gI1 ⟨0⟩ "Plains"
  let gI2 := Idle.settle (mustApply gI1 ⟨0⟩ (.playLand plGy.id)) 40
  let icetillTwoLands := onBattlefield gI2 "Forest" && onBattlefield gI2 "Plains"
  -- 5263: Fungal Colossus (MV 7) cast for {3}{G} (4 mana < MV 7) countered by Unravel -> caster of Unravel draws a card!
  let gU0 := everyColor (addToHand (addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) unravel ⟨1⟩) ⟨1⟩ 4
  let gU1 := withMana gU0 ⟨0⟩ .green 4
  let fc := handCardNamed gU1 ⟨0⟩ "Fungal Colossus"
  let gU2 := mustApply (mustApply gU1 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay
  let fcStackId := (gU2.stack.find? (fun e => (gU2.object! e.objectId).name == "Fungal Colossus")).get!.objectId
  let gU3 := mustApply gU2 ⟨0⟩ .pass
  let unr := handCardNamed gU3 ⟨1⟩ "Unravel"
  let gU4 := Idle.settle (mustApply (proposeTargeted gU3 ⟨1⟩ unr.id (.card fcStackId)) ⟨1⟩ .pay) 40
  let unravelDrew := !onBattlefield gU4 "Fungal Colossus" && (gU4.handObjects ⟨1⟩).size == 1
  imagoOverwriteOk && icetillTwoLands && unravelDrew

/-! ## 5265–5276 — Printed-only copies, X-once-at-resolution, and LKI triggers -/

#guard (eoeRuling 5265).comment.contains "copies exactly what was printed on the original permanent and nothing else"
#guard (eoeRuling 5266).comment.contains "copy exactly what was printed on the original permanent and nothing else"
#guard (eoeRuling 5267).comment.contains "The value of X is calculated only once, as Cerebral Download resolves"
#guard (eoeRuling 5268).comment.contains "The value of X is calculated only once, as Consult the Star Charts resolves"
#guard (eoeRuling 5269).comment.contains "The value of X is calculated only once, as Famished Worldsire's last ability resolves"
#guard (eoeRuling 5270).comment.contains "The value of X is calculated only once, as Focus Fire resolves"
#guard (eoeRuling 5271).comment.contains "The value of X is calculated only once, as Hemosymbic Mite's ability resolves"
#guard (eoeRuling 5272).comment.contains "The value of X is calculated only once, as Monoist Circuit-Feeder's last ability resolves"
#guard (eoeRuling 5273).comment.contains "The value of X is calculated only once, as Ouroboroid's ability resolves"
#guard (eoeRuling 5274).comment.contains "The value of X is determined only once, as All-Fates Scroll's last ability resolves"
#guard (eoeRuling 5275).comment.contains "permanent's mana value as it last existed on the battlefield"
#guard (eoeRuling 5276).comment.contains "sacrificed creature's power as it last existed on the battlefield"

#guard
  -- 5266: Devastating Onslaught copying a tapped Grizzly Bears with a +1/+1 counter creates an UNTAPPED 2/2 with 0 counters!
  let g0 := everyColor (addPermanent (addToHand eoeMain4 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.addCounters bears0 .plusOnePlusOne 1).becomeTapped bears0
  let dev := handCardNamed g1 ⟨0⟩ "Devastating Onslaught"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears0.id))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let copyBear := (g3.battlefield.filter (fun o => o.name == "Grizzly Bears" && o.id != bears0.id))[0]!
  let printedCopyOk := !copyBear.status.tapped && copyBear.status.counterCount .plusOnePlusOne == 0 &&
    g3.power copyBear == 2 && g3.toughness copyBear == 2
  -- 5273: Ouroboroid (1/3) puts 1 +1/+1 counter on each creature you control at beginning of combat!
  let gO0 := addPermanent (addPermanent eoeMain4 ouroboroid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gO1 := skipTo gO0 .declareAttackers 40
  let ouroboroidOk := counters gO1 "Ouroboroid" == 1 && counters gO1 "Grizzly Bears" == 1
  printedCopyOk && ouroboroidOk

/-! ## 5279–5294 — Cryoshatter LTB, Bracelet choices, Gene Pollinator, Food single-sac, Roving Actuator, Attack target, Selfcraft Mechan, Singularity Rupture, Worldsire, Play timing, Mutinous Massacre -/

#guard (eoeRuling 5279).comment.contains "even if Cryoshatter has left the battlefield or is somehow enchanting a different creature"
#guard (eoeRuling 5280).comment.contains "make all choices and decisions that player is allowed to make or is told to make during that turn"
#guard (eoeRuling 5281).comment.contains "You must have controlled Gene Pollinator continuously since the beginning of your most recent turn"
#guard (eoeRuling 5282).comment.contains "can't sacrifice Dubious Delicacy to activate one of its own abilities and also"
#guard (eoeRuling 5283).comment.contains "can't sacrifice a Nutrient Block to activate its own last ability and also"
#guard (eoeRuling 5284).comment.contains "can't sacrifice a single Food to pay the cost of its own ability and also"
#guard (eoeRuling 5285).comment.contains "cast the copy while Roving Actuator's ability is resolving and still on the stack"
#guard (eoeRuling 5286).comment.contains "choose the player, planeswalker, or battle the creature you put onto the battlefield is attacking"
#guard (eoeRuling 5287).comment.contains "choose the player, planeswalker, or battle the token is attacking"
#guard (eoeRuling 5288).comment.contains "a second \"reflexive\" ability triggers when you sacrifice an artifact this way"
#guard (eoeRuling 5289).comment.contains "You don't have to choose any targets for Singularity Rupture"
#guard (eoeRuling 5290).comment.contains "may choose not to sacrifice any lands for the devour land ability"
#guard (eoeRuling 5291).comment.contains "cast with the permission granted by Territorial Bruntar's landfall ability"
#guard (eoeRuling 5292).comment.contains "played with the permission granted by Memorial Vault's ability"
#guard (eoeRuling 5293).comment.contains "played with the permission granted by Possibility Technician's first ability"
#guard (eoeRuling 5294).comment.contains "You'll untap all creatures, including those you already control. They'll also gain haste even if they were already untapped"

#guard
  -- 5281: Summoning-sick Gene Pollinator CANNOT activate its {T} ability;
  -- an old Gene Pollinator CAN tap a summoning-sick Craw Wurm to add mana!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 grizzlyBears ⟨0⟩ ⟨0⟩) genePollinator ⟨0⟩) ⟨0⟩ 4
  let gpHand := handCardNamed g0 ⟨0⟩ "Gene Pollinator"
  let gSick := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gpHand.id)) ⟨0⟩ .pay) 40
  let gp0 := namedPermanent gSick "Gene Pollinator"
  let sickCantActivate := match gSick.apply ⟨0⟩ (.activateManaAbility gp0.id 0 #[.colored .green] #[(namedPermanent gSick "Grizzly Bears").id]) with | .error _ => true | .ok _ => false
  let g1 := advanceToPlayerMain4 gSick ⟨0⟩
  let g2 := everyColor (addToHand g1 crawWurm ⟨0⟩) ⟨0⟩ 6
  let cwHand := handCardNamed g2 ⟨0⟩ "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast cwHand.id)) ⟨0⟩ .pay) 40
  let gp1 := namedPermanent g3 "Gene Pollinator"
  let cwSick := namedPermanent g3 "Craw Wurm"
  let poolBefore := (g3.player ⟨0⟩).manaPool.total
  let g5 := mustApply g3 ⟨0⟩ (.activateManaAbility gp1.id 0 #[.colored .green] #[cwSick.id])
  let oldCanTapSick := cwSick.status.summoningSick &&
    (g5.player ⟨0⟩).manaPool.total == poolBefore + 1 &&
    (namedPermanent g5 "Craw Wurm").status.tapped
  -- 5288: Selfcraft Mechan sacrifices Nutrient Block -> reflexive trigger puts +1/+1 counter & draws (plus NB draw = 2)!
  let gM0 := everyColor (addPermanent (addToHand eoeMain4 selfcraftMechan ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sm := handCardNamed gM0 ⟨0⟩ "Selfcraft Mechan"
  let nb := namedPermanent gM0 "Nutrient Block"
  let gM1 := passBoth (mustApply (mustApply gM0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay)
  let gM2 := passBoth gM1
  let gM3 := match gM2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gM2 ⟨0⟩ (.choosePermanents #[nb.id])
    | _ => gM2
  let gM5 := Idle.settle gM3 40
  let smBf := namedPermanent gM5 "Selfcraft Mechan"
  let gM6 := match gM5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gM5 ⟨0⟩ (.target (.permanent smBf.id))) 40
    | _ => gM5
  let selfcraftOk := !onBattlefield gM6 "Nutrient Block" &&
    counters gM6 "Selfcraft Mechan" == 1 &&
    (gM6.handObjects ⟨0⟩).size == 2
  -- 5294: Mutinous Massacre choosing "odd" keeps Grizzly Bears (MV 2), untaps it AND gives it haste!
  let gMM0 := everyColor (addPermanent (addToHand eoeMain4 mutinousMassacre ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let gbMM := namedPermanent gMM0 "Grizzly Bears"
  let gMM1 := gMM0.becomeTapped gbMM
  let mm := handCardNamed gMM1 ⟨0⟩ "Mutinous Massacre"
  let gMM2 := passBoth (mustApply (mustApply gMM1 ⟨0⟩ (.cast mm.id)) ⟨0⟩ .pay)
  let gMM3 := match gMM2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gMM2 ⟨0⟩ (.chooseMode 0)) 40
    | _ => Idle.settle gMM2 40
  let gbAfter := namedPermanent gMM3 "Grizzly Bears"
  let massacreOk := onBattlefield gMM3 "Grizzly Bears" &&
    !gbAfter.status.tapped && gMM3.hasSimpleKeyword gbAfter .haste
  sickCantActivate && oldCanTapSick && selfcraftOk && massacreOk

end Mtg.Engine.EoeRulingTests.Part4
