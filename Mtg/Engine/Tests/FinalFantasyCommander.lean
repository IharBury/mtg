import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—FINAL FANTASY Commander (FIC) card & mechanic live gameplay tests

Comprehensive live `Game` checks covering flagship FIC commanders and
multi-step cards:
- **`Cloud, Ex-SOLDIER`** (`6043`): ETB attaches Equipment, attacking draws per
  equipped attacker and creates two Treasures at power ≥ 7.
- **`Y'shtola, Night's Blessed`** (`6034`, `6035`): casting noncreature MV ≥ 3
  deals 2 damage to each opponent and gains 2 life; end step draws a card if a
  player lost 4+ life this turn.
- **`Celes, Rune Knight`** (`6049`): ETB discards 0 cards and draws 1; another
  creature entering from a graveyard puts a `+1/+1` counter on each creature
  you control.
- **`Coin of Fate`** (`940`, `1863`): exiling 2 creature cards and sacrificing
  Coin of Fate lets an opponent choose 1 exiled creature card for the bottom of
  library while returning the OTHER creature card (not the sacrificed Coin of
  Fate) to the battlefield tapped, and makes you the monarch.
- **`Rejoin the Fight`**: mills 3 cards, opponent chooses a creature card in
  your graveyard, and returns it to the battlefield under your control.
- **`Mog, Moogle Warrior`** (`5787`): APNAP optional discard-and-draw creates
  at most one 1/2 Moogle token when ≥ 1 creature card is discarded and puts at
  most one `+1/+1` counter on each Moogle when ≥ 1 noncreature card is
  discarded.
- **`Strago and Relm`** (`6045`): casts an exiled creature free immediately
  during resolution, granting it haste and an end-step sacrifice trigger.
- **`Squall, Gunblade Duelist`** (`5835`, `5956`): chooses a number as it
  enters; triggers only when an attacking creature has matching power or
  toughness, dealing damage equal to Squall's power (using LKI if Squall died).
- **`Kefka, Dancing Mad`** (`5794`, `6048`, `6052`): end step exiles a random
  card from each opponent's graveyard, lets you cast it free immediately, and
  causes its owner to lose life equal to its mana value.
- **`Yuna, Grand Summoner`** (`6075`): mana ability gives your next creature
  spell two additional `+1/+1` counters; dies trigger counts ALL counters on
  the dying permanent (not just `+1/+1`).
-/

namespace Mtg.Engine.Tests.FinalFantasyCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FicRulingTests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFic (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Cloud, Ex-SOLDIER` (`6043`) -/

#guard (ficRuling 6043).comment.contains "attach an Equipment to Cloud"

#guard
  -- Cloud enters, attaches a +3/+0 Equipment (reaching power 7!), attacks -> draws 1 card and
  -- creates 2 Treasure tokens!
  let swordDef := fromOracle [
    "Buster Test",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "Equip {2}"
  ]
  let g0 := everyColor (addToLibraryTop (addPermanent (addToHand ficMain cloudExSOLDIER ⟨0⟩) swordDef ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let clH := handCardNamed g0 ⟨0⟩ "Cloud, Ex-SOLDIER"
  let gEtb := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast clH.id)) ⟨0⟩ .pay)
  let sw := namedPermanent gEtb "Buster Test"
  let gEq := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent sw.id))) 40
  let cloudBf := namedPermanent gEq "Cloud, Ex-SOLDIER"
  let pow7 := gEq.power cloudBf == 7
  let gAtk := mustApply (skipToPending gEq .declareAttackers 40) ⟨0⟩ (.declareAttackers #[cloudBf.id])
  let gAfterTrig := Idle.settle gAtk 40
  let drewOne := (gAfterTrig.handObjects ⟨0⟩).size == 1
  let twoTreasures := (gAfterTrig.battlefield.filter (fun o => gAfterTrig.hasSubtype o .treasure)).size == 2
  pow7 && drewOne && twoTreasures

/-! ## `Y'shtola, Night's Blessed` (`6034`, `6035`) -/

#guard (ficRuling 6034).comment.contains "resolves before the spell that caused it to trigger"
#guard (ficRuling 6035).comment.contains "checks at the moment it would trigger to see if a player lost 4 or more life"

#guard
  -- 6034 / 6035: Casting two noncreature MV 3 spells triggers Y'shtola twice (4 life lost by ⟨1⟩,
  -- +4 life to ⟨0⟩) -> at beginning of end step, Y'shtola draws 1 card!
  let div3 := fromOracle ["Test Scroll", "{2}{U}", "Sorcery", "Scry 1."]
  let g0 := withBlueMana (addToLibraryTop (addToHand (addToHand (addPermanent ficMain yshtolaNightsBlessed ⟨0⟩ ⟨0⟩) div3 ⟨0⟩) div3 ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 8
  let s1 := handCardNamed g0 ⟨0⟩ "Test Scroll"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g1 ⟨0⟩ "Test Scroll"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  let pingAndGain := (g2.player ⟨1⟩).life == 16 && (g2.player ⟨0⟩).life == 24
  let handBeforeEnd := (g2.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo g2 .end 80) 40
  let drewAtEnd := (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  pingAndGain && drewAtEnd

/-! ## `Celes, Rune Knight` (`6049`) -/

#guard (ficRuling 6049).comment.contains "choose to discard no cards and just draw a card"

#guard
  -- 6049: Celes enters, discarding 0 cards still draws 1 card; then returning a creature from
  -- graveyard onto battlefield triggers Celes to put a +1/+1 counter on each creature you control!
  let g0 := everyColor (addToLibraryTop (addToHand (addToGraveyard ficMain grizzlyBears ⟨0⟩) celesRuneKnight ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let celH := handCardNamed g0 ⟨0⟩ "Celes, Rune Knight"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast celH.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle g1 40
  let drew1 := (g2.handObjects ⟨0⟩).size == 1
  let bearGy := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  let (g3, newBearId) := g2.putOntoBattlefield bearGy.id ⟨0⟩
  let g4 := Idle.settle ((g3.afterPermanentEnters (g3.object! newBearId)).receivePriority ⟨0⟩) 40
  let celesBuffed := (namedPermanent g4 "Celes, Rune Knight").status.plusOnePlusOne == 1
  let bearBuffed := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 1
  drew1 && celesBuffed && bearBuffed

/-! ## `Coin of Fate` (`940`, `1863`) -/

#guard
  -- Coin of Fate: {3}{W}, {T}, Exile 2 creature cards from your graveyard, Sacrifice Coin of Fate:
  -- Opponent chooses Grizzly Bears -> Grizzly Bears goes to bottom of library, Hill Giant (NOT
  -- sacrificed Coin of Fate!) returns to battlefield tapped, and ⟨0⟩ becomes the monarch!
  let g0 := withWhiteMana (addPermanent (addToGraveyard (addToGraveyard ficMain grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) coinOfFate ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let coin := namedPermanent g0 "Coin of Fate"
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let gAct0 := mustApply g0 ⟨0⟩ (.activate coin.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bearGy.id, giantGy.id])
    | _ => gPaid
  let gRes0 := passBoth gAct1
  -- Opponent chooses Grizzly Bears to put on bottom of library!
  let bearEx := (exiledCopies gRes0 "Grizzly Bears")[0]!
  let gDone := Idle.settle (mustApply gRes0 ⟨1⟩ (.choosePermanents #[bearEx.id])) 40
  let giantReturnedTapped := onBattlefield gDone "Hill Giant" && (namedPermanent gDone "Hill Giant").status.tapped
  let bearInLib := gDone.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .library ⟨0⟩)
  let coinNotReturned := !onBattlefield gDone "Coin of Fate"
  let isMonarch := (gDone.player ⟨0⟩).isMonarch
  giantReturnedTapped && bearInLib && coinNotReturned && isMonarch

/-! ## `Rejoin the Fight` -/

#guard
  -- Rejoin the Fight mills 3 cards, opponent chooses a creature card in your graveyard, and it
  -- returns to the battlefield under your control!
  let g0 := withBlackMana (addToHand ficMain rejoinTheFight ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let rtfH := handCardNamed g0 ⟨0⟩ "Rejoin the Fight"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rtfH.id)) ⟨0⟩ .pay)
  let bearGy := namedGraveyardCard g1 ⟨0⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.choosePermanents #[bearGy.id])) 40
  onBattlefield gDone "Grizzly Bears"

/-! ## `Mog, Moogle Warrior` (`5787`) -/

#guard (ficRuling 5787).comment.contains "Additional creature cards discarded beyond the first won't result in additional Moogle tokens"

#guard
  -- 5787: At end step, ⟨0⟩ discards a creature (Grizzly Bears) and ⟨1⟩ discards a noncreature (Mountain) ->
  -- both draw a card, ⟨0⟩ creates 1 Moogle token AND puts a +1/+1 counter on each Moogle ⟨0⟩ controls!
  let g0 := addPermanent ficMain mogMoogleWarrior ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) mountain ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨1⟩
  let gEnd := skipTo g0 .end 60
  let g1 := passBoth gEnd
  -- ⟨0⟩ accepts and discards Grizzly Bears; ⟨1⟩ accepts and discards Mountain!
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[(handCardNamed g2 ⟨0⟩ "Grizzly Bears").id])
  let g4 := mustApply g3 ⟨1⟩ .accept
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[(handCardNamed g4 ⟨1⟩ "Mountain").id])) 40
  let moogles := g5.battlefield.filter (fun o => g5.hasSubtype o (CardSubtype.ofName "Moogle") && g5.controlledBy o ⟨0⟩)
  let twoMoogles := moogles.size == 2
  let bothBuffed := moogles.all (·.status.plusOnePlusOne == 1)
  twoMoogles && bothBuffed

/-! ## `Strago and Relm` (`6045`) -/

#guard (ficRuling 6045).comment.contains "cast the card while Strago and Relm's ability is resolving and still on the stack"

#guard
  -- 6045: Strago and Relm's Sketch and Lore ({2}{R}, {T}) exiles from opponent's library until
  -- Grizzly Bears and lets you cast it free immediately -> enters with haste AND end-step sacrifice!
  let g0 := withRedMana (readyCreaturesFic (addToLibraryTop (addPermanent ficMain stragoAndRelm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)) ⟨0⟩ 4
  let sr := namedPermanent g0 "Strago and Relm"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate sr.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gTrig := passBoth gAct
  -- Cast the exiled Grizzly Bears free during resolution!
  let gCast :=
    match gTrig.pending with
    | .resolutionChoice _ _ =>
      let bearEx := (exiledCopies gTrig "Grizzly Bears")[0]!
      Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[bearEx.id])) 40
    | _ => Idle.settle gTrig 40
  let bearBf := namedPermanent gCast "Grizzly Bears"
  let hasHaste := gCast.hasHaste bearBf
  let gEnd := Idle.settle (skipTo gCast .end 80) 40
  let sacdAtEnd := !onBattlefield gEnd "Grizzly Bears"
  hasHaste && sacdAtEnd

/-! ## `Squall, Gunblade Duelist` (`5835`, `5956`) -/

#guard (ficRuling 5835).comment.contains "use its power as it last existed on the battlefield"
#guard (ficRuling 5956).comment.contains "checks the power and toughness of the attacking creatures at the moment it would trigger"

#guard
  -- 5956: Squall enters choosing 2 -> triggers when Grizzly Bears (2/2) attacks ⟨1⟩ (deals 3 damage),
  -- does NOT trigger when only Hill Giant (3/3) attacks ⟨1⟩!
  let g0 := everyColor (addPermanent (addPermanent (addToHand ficMain squallGunbladeDuelist ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sqH := handCardNamed g0 ⟨0⟩ "Squall, Gunblade Duelist"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sqH.id)) ⟨0⟩ .pay)
  -- Choose 2 as Squall enters!
  let gCh :=
    match gCast.pending with
    | .chooseReplacement _ choices =>
      let idx := (choices.findIdx? fun c => c.kind == .asEntersChooseNumber 2).getD 2
      Idle.settle (mustApply gCast ⟨0⟩ (.chooseMode idx)) 40
    | _ => Idle.settle gCast 40
  let gReady := readyCreaturesFic gCh
  -- Attack with Hill Giant (3/3) only -> Squall does NOT trigger (⟨1⟩ stays at 20 during declare attackers)!
  let gAtkHg := mustApply (skipToPending gReady .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gReady "Hill Giant").id])
  let noTrigFor3 := gAtkHg.stack.isEmpty
  -- Attack with Grizzly Bears (2/2) -> Squall triggers and deals 3 damage to ⟨1⟩!
  let gAtkBear := mustApply (skipToPending gReady .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gReady "Grizzly Bears").id])
  let gAfterTrig := Idle.settle gAtkBear 40
  let dealt3 := (gAfterTrig.player ⟨1⟩).life == 17
  noTrigFor3 && dealt3

/-! ## `Kefka, Dancing Mad` (`5794`, `6048`, `6052`) -/

#guard (ficRuling 5794).comment.contains "Cards you choose not to cast this way (or can't cast this way) remain in exile"
#guard (ficRuling 6052).comment.contains "choose which spells to cast (if any) as Kefka's last ability resolves"

#guard
  -- 6052 / 5794: At your end step, Kefka exiles a card at random from opponent's graveyard (Hill Giant,
  -- MV 4); casting it free puts Hill Giant onto your battlefield and causes ⟨1⟩ (its owner) to lose 4 life!
  let g0 := addPermanent (addToGraveyard ficMain hillGiant ⟨1⟩) kefkaDancingMad ⟨0⟩ ⟨0⟩
  let gEnd := passBoth (skipTo g0 .end 60)
  let gCast :=
    match gEnd.pending with
    | .resolutionChoice _ _ =>
      let hgEx := (exiledCopies gEnd "Hill Giant")[0]!
      Idle.settle (mustApply gEnd ⟨0⟩ (.choosePermanents #[hgEx.id])) 40
    | _ => Idle.settle gEnd 40
  let stoleGiant := onBattlefield gCast "Hill Giant" && gCast.controlledBy (namedPermanent gCast "Hill Giant") ⟨0⟩
  let oppLost4 := (gCast.player ⟨1⟩).life == 16
  stoleGiant && oppLost4

/-! ## `Yuna, Grand Summoner` (`6075`) -/

#guard (ficRuling 6075).comment.contains "counts all counters that were on the permanent, not just +1/+1 counters"

#guard
  -- 6075: Yuna's dies trigger counts ALL counters (2 +1/+1 + 1 shield = 3 total) on a dying creature
  -- you control and puts 3 +1/+1 counters on target creature!
  let g0 := addPermanent (addPermanent (addPermanent ficMain yunaGrandSummoner ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.recordPutCounters bear.id .plusOnePlusOne 2
  let g0 := g0.recordPutCounters bear.id .shield 1
  -- Sacrifice Grizzly Bears (bypasses shield counter!) -> Yuna's dies trigger targets Gray Ogre!
  let g1 := (g0.sacrificeToGraveyard (namedPermanent g0 "Grizzly Bears") "sac").receivePriority ⟨0⟩
  let ogre := namedPermanent g1 "Gray Ogre"
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent ogre.id))
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  (namedPermanent g4 "Gray Ogre").status.plusOnePlusOne == 3

end Mtg.Engine.Tests.FinalFantasyCommander
