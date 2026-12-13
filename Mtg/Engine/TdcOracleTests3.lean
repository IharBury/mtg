import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for new TDC mechanics and rules:
- `Steward of the Harvest` (`6577–6580`): copying intrinsic basic-land mana
  abilities from exiled land cards onto controlled creatures while excluding
  non-activated abilities.
- `Reunion of the House` (`6529–6531`): total-power-10 targeting constraint
  (with unlimited 0-power targets) and resolution-time CDA power growth making
  the entire target selection illegal.
- `Leyline Tyrant` (`6488–6491`): unspent red mana retention across steps and
  phases, emptying after departure, and death-triggered `payAnyMana` CR 603.12
  reflexive damage trigger.
- `Myr Battlesphere` (`6511–6513`): tapping summoning-sick Myr on attack,
  and tapping Myr via LKI even after `Myr Battlesphere` leaves the battlefield.
- `Tempt with Vengeance` (`6588–6589`): 3-player turn-order tempting offer
  with simultaneous accepting-opponent tokens and controller bonus tokens.
- `Timeless Witness` (`6608–6611`): Eternalize (CR 702.129) graveyard sorcery
  activation exiling as cost and creating a `4/4` black Zombie Human Shaman
  token with mana value 0 and its ETB trigger.
- `Transcendent Dragon` (`153`, `6218`, `6617`): Flash counter-exile with
  immediate resolution-time free casting ignoring sorcery timing.
- `Thundermane Dragon` (`386`, `6604`, `6605`): casting power 4+ creature
  spells from the top of the library with until-end-of-turn haste.
-/

namespace Mtg.Engine.TdcRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def tdcThreeMain3 : Game :=
  emptyHand (emptyHand (emptyHand (skipTo threeStarted .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErrTdc3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc3 (applyIdle g) pred n

/-! ## `Steward of the Harvest` (`6577–6580`) -/

#guard (tdcRuling 6577).comment.contains "Creatures you control gain only activated abilities of the exiled land cards"
#guard (tdcRuling 6578).comment.contains "Activated abilities contain a colon"
#guard (tdcRuling 6579).comment.contains "treat the version of that ability on each creature you control as though it referenced the creature that has it by name instead"
#guard (tdcRuling 6580).comment.contains "Land cards with one or more basic land types have the intrinsic activated ability"

#guard
  -- 6580: Exiling a basic Mountain with Steward of the Harvest grants `{T}: Add {R}`
  -- to Grizzly Bears, which can tap to add {R}!
  let g0 := withGreenMana (addToGraveyard (addPermanent (addToHand tdcMain3 stewardOfTheHarvest ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := readyBfTdc3 g0
  let stw := handCardNamed g0 ⟨0⟩ "Steward of the Harvest"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast stw.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc3 gCast (fun | .chooseTargets .. => true | _ => false) 40
  let mtnGy := graveyardCard gTgt ⟨0⟩ "Mountain"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.targets #[.card mtnGy.id])) 40
  let bears := namedPermanent gDone "Grizzly Bears"
  let gTapped := mustApply gDone ⟨0⟩ (.activateManaAbility bears.id 0 #[.colored .red] #[])
  inExile gDone "Mountain" && (gTapped.player ⟨0⟩).manaPool.red == 1 &&
    (namedPermanent gTapped "Grizzly Bears").status.tapped

/-! ## `Reunion of the House` (`6529–6531`) -/

#guard (tdcRuling 6529).comment.contains "can return any combination of creature cards whose powers total 10 or less"
#guard (tdcRuling 6530).comment.contains "Use the power of the creature cards as they exist in your graveyard"
#guard (tdcRuling 6531).comment.contains "the total power of the creature cards may become greater than 10. If this happens, the entire selection of targets is illegal"

#guard
  -- 6529, 6530, 6531:
  -- 1) Total power 8 (Wall of Roots 0 + Hill Giant 3 + Broodcaller Scourge 5) <= 10 succeeds and exiles Reunion!
  -- 2) Total power 12 (Broodcaller Scourge 5 + Broodcaller Scourge 5 + Grizzly Bears 2 = 12 > 10) is rejected!
  -- 3) Resolution-time CDA growth (`Consuming Aberration` grows from 3/3 to 7/7 while on stack,
  --    raising total power from 8 to 12 > 10): entire selection becomes illegal, spell fizzles to graveyard!
  let g0 := withWhiteMana (addToHand tdcMain3 reunionOfTheHouse ⟨0⟩) ⟨0⟩ 8
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 wallOfRoots ⟨0⟩) hillGiant ⟨0⟩) broodcallerScourge ⟨0⟩
  let g0 := addToGraveyard g0 consumingAberration ⟨0⟩
  let rh := handCardNamed g0 ⟨0⟩ "Reunion of the House"
  let wGy := graveyardCard g0 ⟨0⟩ "Wall of Roots"
  let hgGy := graveyardCard g0 ⟨0⟩ "Hill Giant"
  let sdGy := graveyardCard g0 ⟨0⟩ "Broodcaller Scourge"
  let caGy := graveyardCard g0 ⟨0⟩ "Consuming Aberration"
  -- Case 1: 0 + 3 + 5 + 0 = 8 <= 10 -> all 4 return, Reunion exiled!
  let gOk := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rh.id)) ⟨0⟩
    (.targets #[.card wGy.id, .card hgGy.id, .card sdGy.id, .card caGy.id])) ⟨0⟩ .pay) 40
  let returnedAll4 := onBattlefield gOk "Wall of Roots" && onBattlefield gOk "Hill Giant" &&
    onBattlefield gOk "Broodcaller Scourge" && inExile gOk "Reunion of the House"
  -- Case 2: two Broodcaller Scourges (5+5) + Grizzly Bears (2) = 12 > 10 -> rejected!
  let gOver := addToGraveyard (addToGraveyard g0 broodcallerScourge ⟨0⟩) grizzlyBears ⟨0⟩
  let rhOver := handCardNamed gOver ⟨0⟩ "Reunion of the House"
  let sds := gOver.objects.filter fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Broodcaller Scourge"
  let gbOver := graveyardCard gOver ⟨0⟩ "Grizzly Bears"
  let gOverProp := mustApply gOver ⟨0⟩ (.cast rhOver.id)
  let overRejected := isErrTdc3 (gOverProp.apply ⟨0⟩ (.targets #[
    .card (sds[0]?.map (·.id) |>.getD ⟨0⟩),
    .card (sds[1]?.map (·.id) |>.getD ⟨0⟩),
    .card gbOver.id]))
  -- Case 3 (6531): Cast targeting Broodcaller Scourge (5) + Consuming Aberration (3 -> total 8 <= 10),
  -- then put 4 more cards in P1's graveyard so Consuming Aberration is 7/7 (total 12 > 10) -> fizzles!
  let gFz0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩
  let rhFz := handCardNamed gFz0 ⟨0⟩ "Reunion of the House"
  let sdFz := graveyardCard gFz0 ⟨0⟩ "Broodcaller Scourge"
  let caFz := graveyardCard gFz0 ⟨0⟩ "Consuming Aberration"
  let gFzCast := mustApply (mustApply (mustApply gFz0 ⟨0⟩ (.cast rhFz.id)) ⟨0⟩
    (.targets #[.card sdFz.id, .card caFz.id])) ⟨0⟩ .pay
  let gFzGrown := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gFzCast forest ⟨1⟩) mountain ⟨1⟩) plains ⟨1⟩) island ⟨1⟩
  let gFzDone := Idle.settle gFzGrown 40
  let fizzledCleanly := !onBattlefield gFzDone "Broodcaller Scourge" && !onBattlefield gFzDone "Consuming Aberration" &&
    inGraveyard gFzDone ⟨0⟩ "Reunion of the House" && !inExile gFzDone "Reunion of the House"
  returnedAll4 && overRejected && fizzledCleanly

/-! ## `Leyline Tyrant` (`6488–6491`) -/

#guard (tdcRuling 6488).comment.contains "You can keep unspent red mana indefinitely while Leyline Tyrant is on the battlefield"
#guard (tdcRuling 6489).comment.contains "restrictions or riders associated with it"
#guard (tdcRuling 6490).comment.contains "Once Leyline Tyrant leaves the battlefield, you have until the end of the current step or phase"
#guard (tdcRuling 6491).comment.contains "While that ability is resolving, you may pay any amount of red mana"

#guard
  -- 6488, 6490, 6491:
  -- 1) Unspent {R} persists into declare attackers while {G} empties at end of precombat main (6488).
  -- 2) Killing Leyline Tyrant triggers `payAnyMana .red`; paying 3 {R} fires the CR 603.12 reflexive
  --    damage trigger targeting P1 -> deals 3 damage (20 -> 17) (6491).
  -- 3) Remaining 1 {R} empties once we leave the phase after Leyline Tyrant died (6490).
  let g0 := addPermanent tdcMain3 leylineTyrant ⟨0⟩ ⟨0⟩
  let g0 := (g0.addMana ⟨0⟩ (.colored .red) 4).addMana ⟨0⟩ (.colored .green) 2
  let gCombat := skipToPending g0 .declareAttackers 40
  let redKeptGreenLost := (gCombat.player ⟨0⟩).manaPool.red == 4 &&
    (gCombat.player ⟨0⟩).manaPool.green == 0
  -- In postcombat main, destroy Leyline Tyrant with two Lightning Bolts (or a 4-damage instant)
  let kill4 := fromOracle [
    "Test Kill",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]
  let gKill0 := withBlackMana (addToHand (skipTo gCombat .postcombatMain 60) kill4 ⟨0⟩) ⟨0⟩ 1
  let kCard := handCardNamed gKill0 ⟨0⟩ "Test Kill"
  let lt := namedPermanent gKill0 "Leyline Tyrant"
  let gKillCast := mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast kCard.id)) ⟨0⟩ (.target (.permanent lt.id))) ⟨0⟩ .pay
  let gPayPrompt := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.payManaX ..)) => true | _ => false) 40
  let gPaid3 := mustApply gPayPrompt ⟨0⟩ (.chooseX 3)
  let gRefTgt := skipUntilPendingTdc3 gPaid3 (fun | .chooseTargets .. => true | _ => false) 30
  let gAfterRef := Idle.settle (mustApply gRefTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let dealt3 := (gAfterRef.player ⟨1⟩).life == 17 && (gAfterRef.player ⟨0⟩).manaPool.red == 1
  -- Advancing past postcombat main empties the remaining 1 {R} now that Leyline Tyrant is gone (6490)!
  let gEnd := skipTo gAfterRef .end 40
  let emptiedAfterGone := (gEnd.player ⟨0⟩).manaPool.red == 0
  redKeptGreenLost && dealt3 && emptiedAfterGone

/-! ## `Myr Battlesphere` (`6511–6513`) -/

#guard (tdcRuling 6511).comment.contains "You choose the value for X as the last ability resolves"
#guard (tdcRuling 6512).comment.contains "This includes Myr that haven't been under your control since your most recent turn began"
#guard (tdcRuling 6513).comment.contains "you can tap untapped Myr you control even if Myr Battlesphere is no longer on the battlefield"

#guard
  -- 6511, 6512, 6513:
  -- 1) Attacking with Myr Battlesphere lets P0 tap 3 summoning-sick Myr tokens (6512) ->
  --    Myr Battlesphere gets +3/+0 (power 7) and deals 3 damage to P1!
  -- 2) Destroying Myr Battlesphere while its attack trigger is on the stack still lets P0 tap 2 Myr
  --    and deal 2 damage to P1 via LKI (6513)!
  let g0 := readyBfTdc3 (addPermanent tdcMain3 myrBattlesphere ⟨0⟩ ⟨0⟩)
  let myrCard := fromOracle ["Myr Token", "Artifact Creature — Myr", "1/1", "Token"]
  let (g0, m1) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m2) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m3) := g0.createOneToken ⟨0⟩ myrCard
  -- Keep the 3 Myr summoning-sick (created this turn)!
  let gAtk := skipToPending g0 .declareAttackers 40
  let bs := namedPermanent gAtk "Myr Battlesphere"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bs.id])
  let gTapPrompt := skipUntilPendingTdc3 gDecl (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let gTapped3 := Idle.settle (mustApply gTapPrompt ⟨0⟩ (.choosePermanents #[m1.id, m2.id, m3.id])) 20
  let pumpedAndPinged := gTapped3.power (namedPermanent gTapped3 "Myr Battlesphere") == 7 &&
    (gTapped3.player ⟨1⟩).life == 17
  -- Case 2 (6513): Kill Myr Battlesphere in response to its attack trigger!
  let killSpell := fromOracle ["Test Doom", "{B}", "Instant", "Destroy target creature."]
  let gK0 := withBlackMana (addToHand gDecl killSpell ⟨0⟩) ⟨0⟩ 1
  let kd := handCardNamed gK0 ⟨0⟩ "Test Doom"
  let bsK := namedPermanent gK0 "Myr Battlesphere"
  let gKillCast := mustApply (mustApply (mustApply gK0 ⟨0⟩ (.cast kd.id)) ⟨0⟩ (.target (.permanent bsK.id))) ⟨0⟩ .pay
  let gTapLki := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let bsAlreadyGone := !onBattlefield gTapLki "Myr Battlesphere"
  let gLkiDone := Idle.settle (mustApply gTapLki ⟨0⟩ (.choosePermanents #[m1.id, m2.id])) 20
  let lkiDealt2 := (gLkiDone.player ⟨1⟩).life == 18
  pumpedAndPinged && bsAlreadyGone && lkiDealt2

/-! ## `Tempt with Vengeance` (`6588–6589`) -/

#guard (tdcRuling 6588).comment.contains "Your opponents decide in turn order whether or not they accept the offer"
#guard (tdcRuling 6589).comment.contains "Then, the effect happens again for you a number of times equal to the number of opponents who accepted"

#guard
  -- 6588, 6589: 3-player game, P0 casts Tempt with Vengeance with X = 2:
  -- P0 creates 2 Elemental tokens with haste; P1 accepts (asked first), P2 declines (asked second) ->
  -- P1 gets 2 tokens, P2 gets 0, and P0 gets 2 + 2 = 4 total Elemental tokens with haste!
  let g0 := withRedMana (addToHand tdcThreeMain3 temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1Choice := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2Choice := mustApply gP1Choice ⟨1⟩ .accept
  let p2AskedNext := match gP2Choice.pending with | .resolutionChoice ⟨2⟩ (.chooseBool ..) => true | _ => false
  let gDone := Idle.settle (mustApply gP2Choice ⟨2⟩ .decline) 40
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p2AskedNext && p0Elems.size == 4 && p1Elems.size == 2 && p2Elems.isEmpty &&
    p0Elems.all (fun e => gDone.hasSimpleKeyword e .haste)

#guard
  -- 6589 (two accepting opponents): Tempt with Vengeance with X = 2 repeats the controller's
  -- "create X tokens" once PER accepting opponent (2 separate creation events, NOT one creation
  -- of 2 * 2 = 4). With Tippy-Toe (+1 Food per creation event) and a batch token-ETB watcher
  -- ("Whenever one or more tokens you control enter, you gain 1 life"):
  --   initial create 2 (+1 Food, +1 life) + 2 separate bonus create-2 events (+2 Food, +2 life)
  -- -> 6 Elementals, 3 Foods (NOT 2), and 23 life (NOT 22)!
  let batchWatcher := fromOracle [
    "Test Token Watcher",
    "{1}{W}",
    "Enchantment",
    "Whenever one or more tokens you control enter, you gain 1 life."
  ]
  let g0 := withRedMana (addToHand (addPermanent (addPermanent tdcThreeMain3
    tippyToeTerrificPartner ⟨0⟩ ⟨0⟩) batchWatcher ⟨0⟩ ⟨0⟩) temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1 := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2 := mustApply gP1 ⟨1⟩ .accept
  let gDone := Idle.settle (mustApply gP2 ⟨2⟩ .accept) 60
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p0Foods := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .food
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p0Elems.size == 6 && p0Foods.size == 3 && (gDone.player ⟨0⟩).life == 23 &&
    p1Elems.size == 2 && p2Elems.size == 2

/-! ## `Timeless Witness` — Eternalize (`CR 702.129`, `6608–6611`) -/

#guard (tdcRuling 6608).comment.contains "If a creature card with eternalize is put into your graveyard during your main phase"
#guard (tdcRuling 6609).comment.contains "Once you've activated an eternalize ability, the card is immediately exiled"
#guard (tdcRuling 6610).comment.contains "The token copies exactly what was printed on the original card and nothing else, except the characteristics specifically modified by eternalize"
#guard (tdcRuling 6611).comment.contains "Its base power and toughness are 4/4. It has no mana cost, and thus its mana value is 0"

#guard
  -- 6609, 6611: Activate Timeless Witness's Eternalize {5}{G}{G} from graveyard:
  -- 1) Timeless Witness is immediately exiled as a cost before the ability resolves (6609).
  -- 2) Resolving creates a 4/4 black Zombie Human Shaman token copy with mana value 0 (6611),
  --    whose ETB trigger returns Lightning Bolt from graveyard to hand!
  let g0 := withGreenMana (addToGraveyard (addToGraveyard tdcMain3 timelessWitness ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 7
  let tw := graveyardCard g0 ⟨0⟩ "Timeless Witness"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tw.id 0)) ⟨0⟩ .pay
  let exiledImmediately := inExile gAct "Timeless Witness" && !inGraveyard gAct ⟨0⟩ "Timeless Witness"
  let gTgt := skipUntilPendingTdc3 gAct (fun | .chooseTargets .. => true | _ => false) 40
  let boltGy := graveyardCard gTgt ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card boltGy.id))) 40
  let tok := namedPermanent gDone "Timeless Witness"
  let tokOk := tok.printed.isToken && gDone.power tok == 4 && gDone.toughness tok == 4 &&
    gDone.colors tok == ColorSet.singleton .black &&
    gDone.hasSubtype tok .zombie && gDone.hasSubtype tok .human && gDone.hasSubtype tok .shaman &&
    gDone.objectManaValue tok == 0
  exiledImmediately && tokOk && inHand gDone ⟨0⟩ "Lightning Bolt"

/-! ## `Transcendent Dragon` (`153`, `6218`, `6617`) -/

#guard (tdcRuling 153).comment.contains "you must choose 0 as the value of X when casting it without paying its mana cost"
#guard (tdcRuling 6218).comment.contains "you can't choose to cast it for any alternative costs"
#guard (tdcRuling 6617).comment.contains "you do so as part of the resolution of Transcendent Dragon's last ability"

#guard
  -- 6617: P0 casts Hill Giant (sorcery speed), P1 flashes in Transcendent Dragon in response:
  -- Transcendent Dragon's ETB counters and exiles Hill Giant and lets P1 immediately cast it
  -- without paying its mana cost during P0's turn (ignoring sorcery timing)!
  let g0 := withRedMana (withBlueMana (addToHand (addToHand tdcMain3 hillGiant ⟨0⟩) transcendentDragon ⟨1⟩) ⟨1⟩ 6) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gP0Cast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let td := handCardNamed gP0Cast ⟨1⟩ "Transcendent Dragon"
  let gP1Flash := mustApply (mustApply gP0Cast ⟨1⟩ (.cast td.id)) ⟨1⟩ .pay
  let gTgt := skipUntilPendingTdc3 gP1Flash (fun | .chooseTargets .. => true | _ => false) 40
  let hgStackId := (gTgt.stack.find? fun s => (gTgt.findObject? s.objectId).any (·.printed.name == "Hill Giant")).map (·.objectId) |>.getD ⟨0⟩
  let gCastFree := skipUntilPendingTdc3 (mustApply gTgt ⟨1⟩ (.target (.card hgStackId)))
    (fun | .resolutionChoice ⟨1⟩ (.castDuringResolution ..) => true | _ => false) 40
  let hgExId := (gCastFree.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gCastFree ⟨1⟩ (.cast hgExId)) 60
  onBattlefield gDone "Transcendent Dragon" && onBattlefield gDone "Hill Giant" &&
    (namedPermanent gDone "Hill Giant").controller == some ⟨1⟩

/-! ## `Thundermane Dragon` (`386`, `6604`, `6605`) -/

#guard (tdcRuling 386).comment.contains "If the top card of your library changes while you're casting a spell"
#guard (tdcRuling 6604).comment.contains "Thundermane Dragon lets you look at the top card of your library whenever you want"
#guard (tdcRuling 6605).comment.contains "allows you to cast the top card of your library if the resulting spell is a creature spell with power 4 or greater"

#guard
  -- 6605: Thundermane Dragon:
  -- 1) Top card Grizzly Bears (power 2 < 4) CANNOT be cast from top of library.
  -- 2) Top card Leyline Tyrant (power 4 >= 4) CAN be cast from top of library AND gains haste
  --    until end of turn so it can attack immediately!
  let gLow := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let topLow := (gLow.player ⟨0⟩).library.back?.getD ⟨0⟩
  let lowRejected := isErrTdc3 (gLow.apply ⟨0⟩ (.cast topLow))
  let gHigh := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 8
  let topHigh := (gHigh.player ⟨0⟩).library.back?.getD ⟨0⟩
  let gRes := Idle.settle (mustApply (mustApply gHigh ⟨0⟩ (.cast topHigh)) ⟨0⟩ .pay) 40
  let sd := namedPermanent gRes "Leyline Tyrant"
  let hasHaste := gRes.hasSimpleKeyword sd .haste
  let gAtk := skipToPending gRes .declareAttackers 40
  let sdAtk := namedPermanent gAtk "Leyline Tyrant"
  let canAttackNow := (gAtk.apply ⟨0⟩ (.declareAttackers #[sdAtk.id])).isOk
  lowRejected && hasHaste && canAttackNow

end Mtg.Engine.TdcRulingTests
