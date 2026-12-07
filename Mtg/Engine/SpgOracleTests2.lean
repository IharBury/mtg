import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Special Guests (SPG) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Bridge from Below` (`1973–1976`)
- `Dargo, the Shipwrecker` (`1984–1987`)
- `Underworld Breach` (`1992–2001`)
- `Mirri, Weatherlight Duelist` (`2023–2024`)
- `Mana Crypt` (`2027`)
- `Show and Tell` (`2031–2033`)
- `Brazen Borrower // Petty Theft` (`2046–2052`)
- `Desertion` (`2053–2055`)
-/

namespace Mtg.Engine.SpgRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 1973–1976 — `Bridge from Below`
-/

#guard (spgRuling 1973).comment.contains "only if it's in a graveyard"
#guard (spgRuling 1974).comment.contains "which graveyard it was put into"
#guard (spgRuling 1976).comment.contains "nontoken creature you control"

/- Rulings 1973–1976: Bridge from Below triggers only from your graveyard:
when a nontoken creature you control dies you create a 2/2 black Zombie token;
when an opponent's creature dies Bridge from Below is exiled from your graveyard;
on the battlefield its triggers do not fire. -/
#guard
  let murder := fromOracle ["Murder Test", "{B}", "Instant", "Destroy target creature."]
  let g0 := addToGraveyard (addPermanent (addPermanent spgMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) bridgeFromBelow ⟨0⟩
  let g0 := addToHand (addToHand (withBlackMana g0 ⟨0⟩ 4) murder ⟨0⟩) murder ⟨0⟩
  -- Destroy own nontoken Grizzly Bears -> creates 2/2 black Zombie token, Bridge stays in graveyard
  let bear := namedPermanent g0 "Grizzly Bears"
  let m1 := (g0.handObjects ⟨0⟩)[0]!
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ m1.id (.permanent bear.id)) ⟨0⟩ .pay) 20
  let madeZombie := ((g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .zombie && o.printed.isToken)).size == 1 &&
    inGraveyard g1 ⟨0⟩ "Bridge from Below"
  -- Destroy opponent's Hill Giant -> Bridge from Below is exiled from graveyard
  let giant := namedPermanent g1 "Hill Giant"
  let m2 := (g1.handObjects ⟨0⟩)[0]!
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ m2.id (.permanent giant.id)) ⟨0⟩ .pay) 20
  let exiledBridge := !inGraveyard g2 ⟨0⟩ "Bridge from Below" &&
    (g2.zoneObjects .exile).any (·.name == "Bridge from Below")
  madeZombie && exiledBridge

/-!
## 1984–1987 — `Dargo, the Shipwrecker`
-/

#guard (spgRuling 1984).comment.contains "sacrifice"
#guard (spgRuling 1986).comment.contains "cost reduction is {2}"

/- Rulings 1984–1987:
- Two creatures with Partner (`Dargo, the Shipwrecker` + `Malcolm, Keen-Eyed Navigator`)
  form a legal two-commander deck (`validateCommanderDeck`).
- Casting `Dargo, the Shipwrecker` ({6}{R}) lets you sacrifice any number of artifacts
  and/or creatures as an additional cost, reducing its cost by {2} for each sacrificed
  this way (sacrificing 3 creatures reduces {6}{R} to {R}). -/
#guard
  let partnerOk :=
    (validateCommanderDeck #[dargoTheShipwrecker, malcolmKeenEyedNavigator]
      (Array.replicate 50 mountain ++ Array.replicate 48 island)).isOk
  let g0 := addPermanent (addPermanent (addPermanent spgMain grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 1) dargoTheShipwrecker ⟨0⟩
  let bears := ((g0.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).map (·.id)
  let dargo := handCardNamed g0 ⟨0⟩ "Dargo, the Shipwrecker"
  let g1 := mustApply g0 ⟨0⟩ (.cast dargo.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents bears)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  partnerOk && onBattlefield g3 "Dargo, the Shipwrecker" &&
    ((g3.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).isEmpty

/-!
## 1992–2001 — `Underworld Breach`
-/

#guard (spgRuling 1992).comment.contains "escape"
#guard (spgRuling 1995).comment.contains "graveyard"
#guard (spgRuling 1998).comment.contains "you choose which one to apply"

/- Rulings 1992–2001: Underworld Breach grants nonland cards in your graveyard
"Escape—[mana cost], Exile three other cards from your graveyard"; casting Shock
from the graveyard via Escape exiles 3 other graveyard cards and puts Shock back
into the graveyard upon resolving (not exiled like flashback). -/
#guard
  let g0 := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 shock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 2
  let sh := namedGraveyardCard g0 ⟨0⟩ "Shock"
  let others := ((g0.player ⟨0⟩).graveyard.filter (· != sh.id))
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := mustApply g1 ⟨0⟩ (.choosePermanents others)
  let g2 := Idle.settle g1 20
  (g2.player ⟨1⟩).life == 18 &&
    inGraveyard g2 ⟨0⟩ "Shock" &&
    (g2.zoneObjects .exile).size == 3

/- Ruling 1998 (Flashback + Escape, granted flashbackUntilEot + Escape, and
unpayable-discard Flashback + payable Escape):
- When a flashback spell is in the graveyard alongside Underworld Breach, casting
  it prompts `.graveyardCastPermission` with both Flashback and Escape.
- Choosing Escape pays the mana cost + exiles 3 other cards and puts the spell
  back into the graveyard on resolution (NOT exiled).
- Choosing Flashback pays the flashback cost (no 3-card exile) and exiles the spell.
- `hasPriorityAction` is true even when only Escape ({R}) is affordable and
  Flashback ({4}{R}) is not.
- If Flashback requires discarding a card with an empty hand, Escape is still
  playable directly. -/
#guard
  let fbShock := fromOracle ["Flash Shock Test", "{R}", "Instant",
    "Flash Shock Test deals 2 damage to any target.", "Flashback {4}{R}"]
  let fbDiscShock := fromOracle ["Discard Flash Shock", "{R}", "Instant",
    "Discard Flash Shock deals 2 damage to any target.", "Flashback—{R}, Discard a card."]
  -- 1. Printed Flashback {4}{R} + Underworld Breach Escape ({R}, exile 3)
  let gBase := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gBase := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gBase fbShock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let fs := namedGraveyardCard gBase ⟨0⟩ "Flash Shock Test"
  let others := (gBase.player ⟨0⟩).graveyard.filter (· != fs.id)
  -- With only {R}, Flashback {4}{R} is unaffordable, but Escape {R} IS affordable
  let gOneR := withRedMana gBase ⟨0⟩ 1
  let prioOk := gOneR.hasGameStatePriorityAction ⟨0⟩
  let gCast := mustApply gOneR ⟨0⟩ (.cast fs.id)
  let (promptedBoth, fbIdx, escIdx) := match gCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let fIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .flashback _ => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && fIdx.isSome && eIdx.isSome, fIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  -- Branch A: choose Escape -> pays {R}, exiles 3 others, spell returns to graveyard!
  let gEsc := mustApply gCast ⟨0⟩ (.chooseMode escIdx)
  let gEsc := mustApply gEsc ⟨0⟩ (.target (.player ⟨1⟩))
  let gEsc := mustApply gEsc ⟨0⟩ .pay
  let gEsc := mustApply gEsc ⟨0⟩ (.choosePermanents others)
  let gEsc := Idle.settle gEsc 20
  let choseEscOk := (gEsc.player ⟨1⟩).life == 18 &&
    inGraveyard gEsc ⟨0⟩ "Flash Shock Test" &&
    !(gEsc.zoneObjects .exile).any (·.name == "Flash Shock Test") &&
    (gEsc.zoneObjects .exile).size == 3
  -- Branch B: choose Flashback (with {4}{R}) -> pays {4}{R}, no 3-card exile, spell exiled!
  let gFiveR := mustApply (withRedMana gBase ⟨0⟩ 5) ⟨0⟩ (.cast fs.id)
  let gFb := mustApply gFiveR ⟨0⟩ (.chooseMode fbIdx)
  let gFb := mustApply gFb ⟨0⟩ (.target (.player ⟨1⟩))
  let gFb := Idle.settle (mustApply gFb ⟨0⟩ .pay) 20
  let choseFbOk := (gFb.player ⟨1⟩).life == 18 &&
    !inGraveyard gFb ⟨0⟩ "Flash Shock Test" &&
    (gFb.zoneObjects .exile).any (·.name == "Flash Shock Test") &&
    (gFb.zoneObjects .exile).size == 1
  -- 2. Granted flashbackUntilEot (Sapphire Collector) + Underworld Breach
  let gGrant := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) sapphireCollector ⟨0⟩ ⟨0⟩
  let gGrant := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gGrant shock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gGrant := withRedMana (withBlueMana gGrant ⟨0⟩ 3) ⟨0⟩ 2
  let sh := namedGraveyardCard gGrant ⟨0⟩ "Shock"
  let shOthers := (gGrant.player ⟨0⟩).graveyard.filter (· != sh.id)
  let gGrant := passBoth (mustApply (mustApply (mustApply gGrant ⟨0⟩
    (.activate (namedPermanent gGrant "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card sh.id))) ⟨0⟩ .pay)
  let gGrantCast := mustApply gGrant ⟨0⟩ (.cast sh.id)
  let (grantBoth, gFbIdx, gEscIdx) := match gGrantCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let fIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .flashback _ => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && fIdx.isSome && eIdx.isSome, fIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  -- Choosing Escape does NOT exile Shock (flashbackUntilEot was not applied)
  let gGrantEsc := mustApply gGrantCast ⟨0⟩ (.chooseMode gEscIdx)
  let gGrantEsc := mustApply gGrantEsc ⟨0⟩ (.target (.player ⟨1⟩))
  let gGrantEsc := mustApply gGrantEsc ⟨0⟩ .pay
  let gGrantEsc := Idle.settle (mustApply gGrantEsc ⟨0⟩ (.choosePermanents shOthers)) 20
  let grantEscOk := (gGrantEsc.player ⟨1⟩).life == 18 &&
    inGraveyard gGrantEsc ⟨0⟩ "Shock" &&
    !(gGrantEsc.zoneObjects .exile).any (·.name == "Shock") &&
    (gGrantEsc.zoneObjects .exile).size == 3
  -- Choosing Flashback DOES exile Shock and exiles no other graveyard cards
  let gGrantFb := mustApply gGrantCast ⟨0⟩ (.chooseMode gFbIdx)
  let gGrantFb := mustApply gGrantFb ⟨0⟩ (.target (.player ⟨1⟩))
  let gGrantFb := Idle.settle (mustApply gGrantFb ⟨0⟩ .pay) 20
  let grantFbOk := (gGrantFb.player ⟨1⟩).life == 18 &&
    !inGraveyard gGrantFb ⟨0⟩ "Shock" &&
    (gGrantFb.zoneObjects .exile).any (·.name == "Shock") &&
    (gGrantFb.zoneObjects .exile).size == 1
  -- 3. Unpayable Flashback (discard with empty hand) + payable Escape -> Escape works!
  let gDisc := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gDisc := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gDisc fbDiscShock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gDisc := withRedMana gDisc ⟨0⟩ 1
  let ds := namedGraveyardCard gDisc ⟨0⟩ "Discard Flash Shock"
  let dsOthers := (gDisc.player ⟨0⟩).graveyard.filter (· != ds.id)
  let gDisc1 := mustApply gDisc ⟨0⟩ (.cast ds.id)
  let gDisc1 := mustApply gDisc1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDisc1 := mustApply gDisc1 ⟨0⟩ .pay
  let gDisc1 := Idle.settle (mustApply gDisc1 ⟨0⟩ (.choosePermanents dsOthers)) 20
  let unpayableFbStillEscapes := (gDisc1.player ⟨1⟩).life == 18 &&
    inGraveyard gDisc1 ⟨0⟩ "Discard Flash Shock" &&
    (gDisc1.zoneObjects .exile).size == 3
  prioOk && promptedBoth && choseEscOk && choseFbOk &&
    grantBoth && grantEscOk && grantFbOk && unpayableFbStillEscapes

/- Ruling 1998 (Static graveyard permission + Escape, Beam me up + Escape, and
two Escape abilities):
- Overflow Submatrix (static graveyard permission) + Underworld Breach prompts
  `.graveyardCastPermission` with both `.normalStatic` and `.escape`; choosing
  `.normalStatic` exiles 0 cards while choosing `.escape` exiles 3 cards.
- Federation Resupply (Beam me up) + Underworld Breach allows BOTH `.cast`
  (Escape: exiles 3 cards, creature stays on battlefield, spell returns to graveyard)
  AND `.castWithBeamMeUp` (Beam me up: bounces creature, 0 other cards exiled,
  spell exiled).
- A card with printed Escape + Underworld Breach prompts `.graveyardCastPermission`
  with both Escape costs so the caster can choose either one. -/
#guard
  -- 1. Static graveyard permission (Overflow Submatrix) + Underworld Breach
  let gStatic := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) overflowSubmatrix ⟨0⟩ ⟨0⟩
  let gStatic := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gStatic relentlessDrednok ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gStatic := withBlackMana gStatic ⟨0⟩ 1
  let rd := namedGraveyardCard gStatic ⟨0⟩ "Relentless Drednok"
  let rdOthers := (gStatic.player ⟨0⟩).graveyard.filter (· != rd.id)
  let gStaticCast := mustApply gStatic ⟨0⟩ (.cast rd.id)
  let (staticBoth, normIdx, escIdx) := match gStaticCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let nIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .normalStatic => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && nIdx.isSome && eIdx.isSome, nIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  let gNorm := Idle.settle (mustApply (mustApply gStaticCast ⟨0⟩ (.chooseMode normIdx)) ⟨0⟩ .pay) 20
  let choseNormOk := onBattlefield gNorm "Relentless Drednok" && (gNorm.zoneObjects .exile).isEmpty
  let gEsc := mustApply (mustApply (mustApply gStaticCast ⟨0⟩ (.chooseMode escIdx)) ⟨0⟩ .pay)
    ⟨0⟩ (.choosePermanents rdOthers)
  let gEsc := Idle.settle gEsc 20
  let choseStaticEscOk := onBattlefield gEsc "Relentless Drednok" && (gEsc.zoneObjects .exile).size == 3
  -- 2. Beam me up (Federation Resupply) + Underworld Breach
  let gBmu := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let gBmu := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gBmu federationResupply ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) shock ⟨0⟩
  let res := namedGraveyardCard gBmu ⟨0⟩ "Federation Resupply"
  let resOthers := (gBmu.player ⟨0⟩).graveyard.filter (· != res.id)
  let ogre := namedPermanent gBmu "Gray Ogre"
  -- 2a. `.cast` escapes Federation Resupply for {1}{W} + exile 3; Gray Ogre stays, spell goes to graveyard
  let gBmuEsc := withWhiteMana gBmu ⟨0⟩ 2
  let gBmuEsc := mustApply (mustApply (mustApply gBmuEsc ⟨0⟩ (.cast res.id)) ⟨0⟩ .pay)
    ⟨0⟩ (.choosePermanents resOthers)
  let gBmuEsc := Idle.settle gBmuEsc 20
  let bmuEscOk := onBattlefield gBmuEsc "Gray Ogre" &&
    inGraveyard gBmuEsc ⟨0⟩ "Federation Resupply" &&
    !(gBmuEsc.zoneObjects .exile).any (·.name == "Federation Resupply") &&
    (gBmuEsc.zoneObjects .exile).size == 3
  -- 2b. `.castWithBeamMeUp` casts via Beam me up for {3}{W} + bounce Gray Ogre; 0 other cards exiled, spell exiled
  let gBmuCast := withWhiteMana gBmu ⟨0⟩ 4
  let gBmuCast := Idle.settle (mustApply (mustApply gBmuCast ⟨0⟩ (.castWithBeamMeUp res.id ogre.id)) ⟨0⟩ .pay) 20
  let bmuOwnOk := !onBattlefield gBmuCast "Gray Ogre" &&
    inHand gBmuCast ⟨0⟩ "Gray Ogre" &&
    !inGraveyard gBmuCast ⟨0⟩ "Federation Resupply" &&
    (gBmuCast.zoneObjects .exile).any (·.name == "Federation Resupply") &&
    (gBmuCast.zoneObjects .exile).size == 1
  -- 3. Two Escape abilities (printed Escape {1}{R}, exile 2 + Breach Escape {R}, exile 3)
  let dualEsc := fromOracle ["Dual Escape Test", "{R}", "Sorcery",
    "Dual Escape Test deals 2 damage to any target.",
    "Escape—{1}{R}, Exile two other cards from your graveyard."]
  let gDualEsc := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gDualEsc := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gDualEsc dualEsc ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gDualEsc := withRedMana gDualEsc ⟨0⟩ 2
  let de := namedGraveyardCard gDualEsc ⟨0⟩ "Dual Escape Test"
  let deOthers := (gDualEsc.player ⟨0⟩).graveyard.filter (· != de.id)
  let gDualCast := mustApply gDualEsc ⟨0⟩ (.cast de.id)
  let (twoEscPrompt, printedIdx, breachIdx) := match gDualCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let pIdx := (List.range opts.size).find? (fun i =>
        match (opts[i]! : GyCastOption) with | .escape cs => cs.mana == ManaCost.ofGenericAndColors 1 [.red] | _ => false)
      let bIdx := (List.range opts.size).find? (fun i =>
        match (opts[i]! : GyCastOption) with | .escape cs => cs.mana == ManaCost.ofColors [.red] | _ => false)
      (opts.size == 2 && pIdx.isSome && bIdx.isSome, pIdx.getD 0, bIdx.getD 0)
    | _ => (false, 0, 0)
  let gPrinted := mustApply (mustApply (mustApply (mustApply gDualCast ⟨0⟩ (.chooseMode printedIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents (deOthers.extract 0 2))
  let gPrinted := Idle.settle gPrinted 20
  let printedEscOk := (gPrinted.player ⟨1⟩).life == 18 &&
    inGraveyard gPrinted ⟨0⟩ "Dual Escape Test" && (gPrinted.zoneObjects .exile).size == 2
  let gBreach := mustApply (mustApply (mustApply (mustApply gDualCast ⟨0⟩ (.chooseMode breachIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents deOthers)
  let gBreach := Idle.settle gBreach 20
  let breachEscOk := (gBreach.player ⟨1⟩).life == 18 &&
    inGraveyard gBreach ⟨0⟩ "Dual Escape Test" && (gBreach.zoneObjects .exile).size == 3
  staticBoth && choseNormOk && choseStaticEscOk &&
    bmuEscOk && bmuOwnOk && twoEscPrompt && printedEscOk && breachEscOk

/-!
## 2023–2024 — `Mirri, Weatherlight Duelist`
-/

#guard (spgRuling 2023).comment.contains "attack"
#guard (spgRuling 2024).comment.contains "While Mirri is tapped"

/- Rulings 2023–2024:
- While Mirri attacks, defending player can block with at most 1 creature (declaring 2 blockers is rejected).
- While Mirri is tapped, each opponent can attack you with at most 1 creature. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent spgMain mirriWeatherlightDuelist ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let mirri := namedPermanent g0 "Mirri, Weatherlight Duelist"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Attack with Mirri -> opponent cannot block with 2 creatures, CAN block with 1
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[mirri.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let rejectTwoBlockers := !(gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, mirri.id), (giant.id, mirri.id)])).isOk
  let allowOneBlocker := (gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, mirri.id)])).isOk
  -- On opponent's turn while Mirri is still tapped -> opponent cannot attack with 2 creatures
  let gOpp := skipToPending (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) .declareAttackers 80
  let bear2 := namedPermanent gOpp "Grizzly Bears"
  let giant2 := namedPermanent gOpp "Hill Giant"
  let rejectTwoAttackers := !(gOpp.apply ⟨1⟩ (.declareAttackers #[bear2.id, giant2.id] (some ⟨0⟩))).isOk
  let allowOneAttacker := (gOpp.apply ⟨1⟩ (.declareAttackers #[bear2.id] (some ⟨0⟩))).isOk
  rejectTwoBlockers && allowOneBlocker && rejectTwoAttackers && allowOneAttacker

/-!
## 2027 — `Mana Crypt`
-/

#guard (spgRuling 2027).comment.contains "result of the flip"

private def runUntilManaCryptFlip (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending == Pending.resolveRandom (.chooseIndex 2) then g
    else
      match g.apply g.priority .pass with
      | .ok g' => runUntilManaCryptFlip g' n
      | .error _ => runUntilManaCryptFlip (applyIdle g) n

/- Ruling 2027: Mana Crypt taps for {C}{C}, and at your upkeep flips a coin
(`supplyIndex 0` wins -> 0 damage; `supplyIndex 1` loses -> deals 3 damage to you). -/
#guard
  let g0 := addPermanent spgMain manaCrypt ⟨0⟩ ⟨0⟩
  let mc := namedPermanent g0 "Mana Crypt"
  let gTap := mustApply g0 ⟨0⟩ (.activateManaAbility mc.id 0 #[.colorless, .colorless])
  let manaOk := (gTap.player ⟨0⟩).manaPool.get .colorless == 2
  -- Advance to player 0's next upkeep (skip past turn 1)
  let gUp := skipTo (skipTo g0 .end 40) .upkeep 60
  let gUp := if gUp.activePlayer == ⟨0⟩ then gUp else skipTo (skipTo gUp .end 40) .upkeep 60
  -- Let trigger resolve up to the random coin flip
  let gFlip := runUntilManaCryptFlip gUp 30
  let lifeBefore := (gFlip.player ⟨0⟩).life
  let gWin := Idle.settle (mustApply gFlip ⟨0⟩ (.supplyIndex 0)) 20
  let gLose := Idle.settle (mustApply gFlip ⟨0⟩ (.supplyIndex 1)) 20
  manaOk && (gWin.player ⟨0⟩).life == lifeBefore && (gLose.player ⟨0⟩).life == lifeBefore - 3

/-!
## 2031–2033 — `Show and Tell`
-/

#guard (spgRuling 2031).comment.contains "after all players choose their card"

/- Rulings 2031–2033: Show and Tell lets each player in APNAP order choose an
artifact, creature, enchantment, or land card from hand (not instants/sorceries)
and puts them onto the battlefield simultaneously under their owners' control. -/
#guard
  let g0 := addToHand (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4) showAndTell ⟨0⟩)
    grizzlyBears ⟨0⟩) shock ⟨0⟩
  let g0 := addToHand (emptyHand g0 ⟨1⟩) hillGiant ⟨1⟩
  let st := handCardNamed g0 ⟨0⟩ "Show and Tell"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let giant := handCardNamed g0 ⟨1⟩ "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast st.id)) ⟨0⟩ .pay)
  -- Player 0 chooses Grizzly Bears (Shock is not eligible), then Player 1 chooses Hill Giant
  let p0ChooseOk := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      spec.candidates.contains bear.id && !spec.candidates.any (fun id => (g1.findObject? id).any (·.name == "Shock"))
    | _ => false
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id])
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[giant.id])) 20
  p0ChooseOk &&
    (g3.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (g3.permanentsOf ⟨1⟩).any (·.name == "Hill Giant")

/-!
## 2046–2052 — `Brazen Borrower // Petty Theft`
-/

#guard (spgRuling 2046).comment.contains "Adventure"

/- Rulings 2046–2052: Casting Petty Theft (Adventure) bounces an opponent's
nonland permanent and exiles the card on an adventure; Brazen Borrower can then
be cast from exile as a 3/1 Flash Flying creature that can block only creatures
with flying. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 6) brazenBorrower ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bb := handCardNamed g0 ⟨0⟩ "Brazen Borrower"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.castAdventure bb.id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let bouncedAndExiled := !onBattlefield g2 "Hill Giant" && inHand g2 ⟨1⟩ "Hill Giant" &&
    (g2.zoneObjects .exile).any (·.name == "Brazen Borrower")
  let exBb := (g2.zoneObjects .exile).find? (·.name == "Brazen Borrower") |>.get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBb.id)) ⟨0⟩ .pay) 20
  bouncedAndExiled && onBattlefield g3 "Brazen Borrower"

/-!
## 2053–2055 — `Desertion`
-/

#guard (spgRuling 2053).comment.contains "put onto the battlefield"

/- Rulings 2053–2055: Countering a creature spell with Desertion puts it onto
the battlefield under Desertion's controller's control instead of into its owner's
graveyard; countering an instant/sorcery puts it into its owner's graveyard. -/
#guard
  let g0 := addToHand (withGreenMana (withBlueMana spgMain ⟨1⟩ 6) ⟨0⟩ 4) grizzlyBears ⟨0⟩
  let g0 := addToHand g0 desertion ⟨1⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let des := handCardNamed g0 ⟨1⟩ "Desertion"
  -- Player 0 casts Grizzly Bears and passes priority to Player 1
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let bearStack := g1.stack.back!.objectId
  -- Player 1 casts Desertion targeting Grizzly Bears
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast des.id)) ⟨1⟩ (.target (.card bearStack))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
  let stoleCreature := (g3.permanentsOf ⟨1⟩).any (·.name == "Grizzly Bears") &&
    !inGraveyard g3 ⟨0⟩ "Grizzly Bears"
  -- Countering a sorcery (Shock/instant) puts it into owner's graveyard instead
  let gS0 := addToHand (withRedMana (withBlueMana spgMain ⟨1⟩ 6) ⟨0⟩ 2) shock ⟨0⟩
  let gS0 := addToHand gS0 desertion ⟨1⟩
  let sh := handCardNamed gS0 ⟨0⟩ "Shock"
  let des2 := handCardNamed gS0 ⟨1⟩ "Desertion"
  let gS1 := mustApply (mustApply (proposeTargeted gS0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shStack := gS1.stack.back!.objectId
  let gS2 := mustApply (mustApply gS1 ⟨1⟩ (.cast des2.id)) ⟨1⟩ (.target (.card shStack))
  let gS3 := Idle.settle (mustApply gS2 ⟨1⟩ .pay) 20
  let counteredInstantToGy := inGraveyard gS3 ⟨0⟩ "Shock" && !onBattlefield gS3 "Shock"
  stoleCreature && counteredInstantToGy

end Mtg.Engine.SpgRulingTests
