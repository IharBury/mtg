import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5095–5161` (plus shared EOE rulings).
-/

namespace Mtg.Engine.EoeRulingTests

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

end Mtg.Engine.EoeRulingTests
