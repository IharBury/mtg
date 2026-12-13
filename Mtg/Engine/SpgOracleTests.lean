import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from SpgOracleTests.lean
/-!
# Special Guests (SPG) Oracle rulings table invariants

Every official Gatherer judge ruling for *Special Guests* (SPG) is recorded in
`uniqueOracleRulings`. Full SPG catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPG rulings live in `Mtg.Engine.SpgOracleTests2`,
`Mtg.Engine.SpgOracleTests3`, `Mtg.Engine.SpgOracleTests4`, and
`Mtg.Engine.Tests.SpecialGuests`.
-/

namespace Mtg.Engine.SpgRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueSpgOracleRulingCount == 428
#guard uniqueSpgOracleRulings.all (fun r => (spgRuling r.id).id == r.id)
#guard uniqueSpgOracleRulings.all (fun r => r.sets.any (· == "spg"))
#guard (uniqueSpgOracleRulings.filter (fun r => r.id ≥ 1964)).size == 358

end Mtg.Engine.SpgRulingTests.Part1

-- Merged from SpgOracleTests2.lean
/-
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

namespace Mtg.Engine.SpgRulingTests.Part2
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

end Mtg.Engine.SpgRulingTests.Part2

-- Merged from SpgOracleTests3.lean
/-
# Engine behavior for Special Guests (SPG) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Port Razer` (`2057–2058`)
- `Notion Thief` (`2060–2062`)
- `Expressive Iteration` (`2070–2072`)
- `Solitude`, `Subtlety`, `Fury` — Evoke (`2073–2079`)
- `Secluded Courtyard` (`2094`)
- `Expropriate` (`2096–2105`)
- `Maddening Hex` (`2116–2126`)
- `Sphinx's Tutelage` (`2136–2137`)
-/

namespace Mtg.Engine.SpgRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 2057–2058 — `Port Razer`
-/

#guard (spgRuling 2057).comment.contains "combat"
#guard (spgRuling 2058).comment.contains "attack"

/- Rulings 2057–2058: Port Razer dealing combat damage to Player 1 untaps each
creature you control and creates an extra combat phase; in that extra combat
phase, Port Razer can't attack Player 1 again (already attacked Player 1 this turn). -/
#guard
  let g0 := addPermanent spgMain portRazer ⟨0⟩ ⟨0⟩
  let pr := namedPermanent g0 "Port Razer"
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gAtk1 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[pr.id] (some ⟨1⟩))
  let gBlk1 := skipToPending gAtk1 .declareBlockers 40
  let gBlk1 := mustApply gBlk1 ⟨1⟩ (.declareBlockers #[])
  -- Advance into the additional combat phase's declare attackers step
  let gAtk2 := skipToPending gBlk1 .declareAttackers 60
  let sameTurnExtraCombat := gAtk2.turnNumber == g0.turnNumber && gAtk2.activePlayer == ⟨0⟩
  let pr2 := namedPermanent gAtk2 "Port Razer"
  let untappedOk := !pr2.status.tapped
  let cantReattackP1 := !(gAtk2.apply ⟨0⟩ (.declareAttackers #[pr2.id] (some ⟨1⟩))).isOk
  sameTurnExtraCombat && untappedOk && cantReattackP1

/-!
## 2060–2062 — `Notion Thief`
-/

#guard (spgRuling 2060).comment.contains "draw"

/- Rulings 2060–2062: While Player 0 controls Notion Thief, an opponent's draw
outside the first draw of their draw step is redirected to Player 0 (Player 1
skips that draw and Player 0 draws instead); Player 1's first draw of their own
draw step is NOT redirected. -/
#guard
  let divination := fromOracle ["Divination Test", "{2}{U}", "Sorcery", "Draw two cards."]
  let g0 := addPermanent spgMain notionThief ⟨0⟩ ⟨0⟩
  let p0H0 := handSize g0 ⟨0⟩
  let p1H0 := handSize g0 ⟨1⟩
  -- Effect causes opponent (Player 1) to draw 2 cards during Player 0's turn -> Player 0 draws 2 instead!
  let g1 := g0.draw ⟨1⟩ 2
  let stolenDraws := handSize g1 ⟨0⟩ == p0H0 + 2 && handSize g1 ⟨1⟩ == p1H0
  -- Advance to Player 1's precombat main (through Player 1's draw step): Player 1 gets their 1 normal draw
  let gP1Main := skipTo (skipTo g0 .end 40) .precombatMain 60
  let normalDrawNotStolen := handSize gP1Main ⟨1⟩ == p1H0 + 1 && handSize gP1Main ⟨0⟩ == p0H0
  -- Now on Player 1's turn, Player 1 casts Divination (2 extra draws) -> both redirected to Player 0!
  let gP1Cast := addToHand (withBlueMana gP1Main ⟨1⟩ 4) divination ⟨1⟩
  let p0H1 := handSize gP1Cast ⟨0⟩
  let p1H1 := handSize gP1Cast ⟨1⟩
  let divCard := handCardNamed gP1Cast ⟨1⟩ "Divination Test"
  let g2 := Idle.settle (mustApply (mustApply gP1Cast ⟨1⟩ (.cast divCard.id)) ⟨1⟩ .pay) 20
  let extraDrawsStolen := handSize g2 ⟨0⟩ == p0H1 + 2 && handSize g2 ⟨1⟩ == p1H1 - 1
  stolenDraws && normalDrawNotStolen && extraDrawsStolen

/-!
## 2070–2072 — `Expressive Iteration`
-/

#guard (spgRuling 2070).comment.contains "play"
#guard (spgRuling 2072).comment.contains "two cards"

/- Rulings 2070–2072:
- With ≥3 cards in library: puts 1 into hand, 1 on bottom, and exiles 1 that you may play this turn.
- With only 2 cards in library: puts 1 into hand and 1 on bottom; none exiled.
- With only 1 card in library: puts 1 into hand; none bottomed or exiled. -/
#guard
  let g0 := addToHand (withBlueMana (withRedMana spgMain ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let ei := handCardNamed g0 ⟨0⟩ "Expressive Iteration"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ei.id)) ⟨0⟩ .pay)
  -- Pick Grizzly Bears for hand
  let bearId := (g1.player ⟨0⟩).library.back!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])
  -- Pick Mountain for bottom (Shock auto-exiles with play permission!)
  let mtnId := (g2.player ⟨0⟩).library.back!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[mtnId])) 20
  let exShock? := (g3.zoneObjects .exile).find? (·.name == "Shock")
  let threeCardOk := inHand g3 ⟨0⟩ "Grizzly Bears" &&
    (g3.player ⟨0⟩).library[0]?.any (fun id => (g3.findObject? id).any (·.name == "Mountain")) &&
    exShock?.any (fun o => !(g3.activePlayPermissions o).isEmpty)
  -- Test 2-card library: clear library to 2 cards -> 1 hand, 1 bottom, 0 exiled!
  let libClear (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g
  let gTwo0 := libClear spgMain ⟨0⟩
  let exBefore := (gTwo0.zoneObjects .exile).size
  let gTwo0 := addToLibraryTop (addToLibraryTop gTwo0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let gTwo0 := addToHand (withBlueMana (withRedMana gTwo0 ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let ei2 := handCardNamed gTwo0 ⟨0⟩ "Expressive Iteration"
  let gTwo1 := passBoth (mustApply (mustApply gTwo0 ⟨0⟩ (.cast ei2.id)) ⟨0⟩ .pay)
  let topId := (gTwo1.player ⟨0⟩).library.back!
  let gTwo2 := Idle.settle (mustApply gTwo1 ⟨0⟩ (.choosePermanents #[topId])) 20
  let twoCardOk := inHand gTwo2 ⟨0⟩ "Grizzly Bears" &&
    (gTwo2.player ⟨0⟩).library.size == 1 &&
    (gTwo2.zoneObjects .exile).size == exBefore
  threeCardOk && twoCardOk

/-!
## 2073–2079 — Evoke (`Solitude`, `Subtlety`, `Fury`)
-/

#guard (spgRuling 2073).comment.contains "evoke cost"

/- Rulings 2073–2079: Evoking Solitude by exiling a white card from hand pays
zero mana, exiles the white card, exiles an opponent's creature (giving them life
equal to its power), and sacrifices Solitude via its evoke ETB trigger; casting
Solitude normally for {3}{W}{W} keeps Solitude on the battlefield. -/
#guard
  let whiteCard := fromOracle ["White Filler", "{W}", "Creature — Human", "1/1"]
  let g0 := addPermanent (addToHand (addToHand spgMain solitude ⟨0⟩) whiteCard ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sol := handCardNamed g0 ⟨0⟩ "Solitude"
  let wf := handCardNamed g0 ⟨0⟩ "White Filler"
  let g1 := mustApply g0 ⟨0⟩ (.cast sol.id)
  let g1 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g1 := mustApply g1 ⟨0⟩ (.choosePermanents #[wf.id])
  let g2 := passBoth g1
  -- Both ETB triggers wait; settle (targeting Hill Giant or idle) -> Solitude is sacrificed
  let g3 := Idle.settle g2 30
  let evokeSacrificed := !onBattlefield g3 "Solitude" && inGraveyard g3 ⟨0⟩ "Solitude" &&
    (g3.zoneObjects .exile).any (·.name == "White Filler")
  -- Normal cast for {3}{W}{W} keeps Solitude on battlefield
  let gN0 := addToHand (withWhiteMana spgMain ⟨0⟩ 5) solitude ⟨0⟩
  let solN := handCardNamed gN0 ⟨0⟩ "Solitude"
  let gN1 := mustApply gN0 ⟨0⟩ (.cast solN.id)
  let gN2 := Idle.settle (mustApply gN1 ⟨0⟩ .pay) 30
  let normalStays := onBattlefield gN2 "Solitude"
  evokeSacrificed && normalStays

/-!
## 2094 — `Secluded Courtyard`
-/

#guard (spgRuling 2094).comment.contains "without a chosen type"

/- Ruling 2094: Secluded Courtyard chooses a creature type as it enters and taps
for mana of any color that can only be spent to cast a creature spell of the
chosen type or activate an ability of a creature or creature card of the chosen type. -/
#guard
  let g0 := addToHand spgMain secludedCourtyard ⟨0⟩
  let sc := handCardNamed g0 ⟨0⟩ "Secluded Courtyard"
  let g1 := mustApply g0 ⟨0⟩ (.playLand sc.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseName "Elf")
  let land := namedPermanent g2 "Secluded Courtyard"
  let choseElf := land.status.chosenCreatureType == some .elf
  -- Tap for {G} restricted to Elf -> can cast Llanowar Elves, CANNOT cast Giant Growth
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility land.id 1 #[.colored .green])
  let gElf := addToHand g3 llanowarElves ⟨0⟩
  let elf := handCardNamed gElf ⟨0⟩ "Llanowar Elves"
  let canCastElf := (gElf.apply ⟨0⟩ (.cast elf.id)).isOk
  let gNonElf := addToHand g3 giantGrowth ⟨0⟩
  let gg := handCardNamed gNonElf ⟨0⟩ "Giant Growth"
  let gNonElf := addPermanent gNonElf grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent gNonElf "Grizzly Bears"
  let gTry := mustApply (proposeTargeted gNonElf ⟨0⟩ gg.id (.permanent bear.id)) ⟨0⟩ .pay
  -- Restricted Elf mana cannot pay Giant Growth, so proposal reverses!
  let cantCastNonElf := !gTry.stack.any (fun e => (gTry.findObject? e.objectId).any (·.name == "Giant Growth"))
  choseElf && canCastElf && cantCastNonElf

/-!
## 2096–2105 — `Expropriate`
-/

#guard (spgRuling 2096).comment.contains "votes"

/- Rulings 2096–2105: Expropriate resolves Council's dilemma starting with
you: voting "time" (mode 0) grants an extra turn; voting "money" (mode 1) lets
you choose a permanent owned by that voter and gain control of it; Expropriate
exiles itself as it resolves. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 9) expropriate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let exp := handCardNamed g0 ⟨0⟩ "Expropriate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay)
  -- Player 0 votes time (mode 0), Player 1 votes money (mode 1)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 1)) 20
  let extraTurnQueued := g3.extraTurns.any (·.player == ⟨0⟩)
  let stoleGiant := (g3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant")
  let exiledSelf := (g3.zoneObjects .exile).any (·.name == "Expropriate") && !inGraveyard g3 ⟨0⟩ "Expropriate"
  extraTurnQueued && stoleGiant && exiledSelf

/-!
## 2116–2126 — `Maddening Hex`
-/

#guard (spgRuling 2116).comment.contains "stays attached"
#guard (spgRuling 2124).comment.contains "roll again"

private def runUntilHexD6Roll (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending == Pending.resolveRandom (.chooseIndex 6) then g
    else
      match g.apply g.priority .pass with
      | .ok g' => runUntilHexD6Roll g' n
      | .error _ => runUntilHexD6Roll (applyIdle g) n

/- Rulings 2116–2126: When enchanted player casts a noncreature spell, Maddening
Hex rolls a d6 (0-based index 4 -> result 5), deals 5 damage to that player, and
in a 2-player game (no other opponent) stays attached to them. -/
#guard
  let g0 := addPermanent spgMain maddeningHex ⟨0⟩ ⟨0⟩
  let hex := namedPermanent g0 "Maddening Hex"
  let g0 := g0.attachAuraToPlayer hex ⟨1⟩
  let g1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let g1 := addToHand (withRedMana g1 ⟨1⟩ 2) shock ⟨1⟩
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let p1Life0 := (g1.player ⟨1⟩).life
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.player ⟨0⟩)) ⟨1⟩ .pay
  -- Maddening Hex triggers on stack above Shock; resolve trigger up to d6 roll
  let gRoll := runUntilHexD6Roll g2 20
  -- Roll 5 (0-based index 4) -> 5 damage to Player 1, Maddening Hex stays attached to Player 1
  let g3 := Idle.settle (mustApply gRoll ⟨0⟩ (.supplyIndex 4)) 20
  let hexAfter := namedPermanent g3 "Maddening Hex"
  (g3.player ⟨1⟩).life == p1Life0 - 5 && hexAfter.attachedToPlayer == some ⟨1⟩

/-!
## 2136–2137 — `Sphinx's Tutelage`
-/

#guard (spgRuling 2136).comment.contains "Colorless is not a color"

/- Rulings 2136–2137: Whenever you draw a card, Sphinx's Tutelage makes target
opponent mill 2 cards; if both are nonland cards that share a color (two red
instants), it repeats until the milled pair does not meet that condition (e.g.
includes a land). -/
#guard
  let g0 := addPermanent spgMain sphinxsTutelage ⟨0⟩ ⟨0⟩
  -- Stack Player 1's library top (last pushed = top):
  -- Mill 1 (top 2): Shock (R) + Lightning Bolt (R) -> nonland + share red -> REPEAT!
  -- Mill 2 (next 2): Mountain (land) + Shock (R) -> includes land -> STOP!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) shock ⟨1⟩
  let gyBefore := (g0.player ⟨1⟩).graveyard.size
  let g1 := g0.draw ⟨0⟩ 1
  let g1 := g1.receivePriority ⟨0⟩
  -- Trigger waits for target opponent (Player 1)
  let g2 := Idle.settle g1 30
  (g2.player ⟨1⟩).graveyard.size == gyBefore + 4

end Mtg.Engine.SpgRulingTests.Part3

-- Merged from SpgOracleTests4.lean
/-
# Engine behavior for Special Guests (SPG) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Eerie Ultimatum` (`2177–2180`)
- `Deafening Silence` (`2192–2194`)
- `Nexus of Fate` (`2199`)
- `Paradox Haze` (`2200–2203`)
- `Magus of the Moon` (`2204–2208`)
- `Burgeoning` (`2209`)
- `Mistbind Clique` (`2210`)
- `Painter's Servant` (`2228–2233`)
- `Sylvan Library` (`2256–2262`)
- `Codie, Vociferous Codex` (`2265–2274`)
- `Library of Leng` (`2275–2283`)
- `Flesh Duplicate` (`2287–2288`)
- `Consign to Memory` (`2289`)
- `Necrodominance` (`2305–2309`)
-/

namespace Mtg.Engine.SpgRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 2177–2180 — `Eerie Ultimatum`
-/

#guard (spgRuling 2177).comment.contains "permanent cards to return"

/- Rulings 2177–2180: Eerie Ultimatum returns any number of permanent cards with
different names from your graveyard to the battlefield (rejecting two copies of
the same card name, accepting distinct names). -/
#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard spgMain grizzlyBears ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := addToHand (withWhiteMana (withBlackMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 3) ⟨0⟩ 2) eerieUltimatum ⟨0⟩
  let eu := handCardNamed g0 ⟨0⟩ "Eerie Ultimatum"
  let bears := ((g0.player ⟨0⟩).graveyard.filter fun id => (g0.findObject? id).any (·.name == "Grizzly Bears"))
  let giant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast eu.id)) ⟨0⟩ .pay)
  -- Choosing two Grizzly Bears is rejected (must have different names)
  let rejectDupName := !(g1.apply ⟨0⟩ (.choosePermanents bears)).isOk
  -- Choosing one Grizzly Bears and one Hill Giant succeeds!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bears[0]!, giant.id])) 20
  rejectDupName && onBattlefield g2 "Grizzly Bears" && onBattlefield g2 "Hill Giant"

/-!
## 2192–2194 — `Deafening Silence`
-/

#guard (spgRuling 2192).comment.contains "noncreature"

/- Rulings 2192–2194: While Deafening Silence is on the battlefield, a player
can cast at most one noncreature spell each turn, while creature spells are not
restricted. -/
#guard
  let g0 := addPermanent spgMain deafeningSilence ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (withGreenMana (withRedMana g0 ⟨0⟩ 4) ⟨0⟩ 4)
    shock ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  -- Second noncreature spell (Shock) is forbidden this turn
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let blocksSecondNoncreature := !(g1.apply ⟨0⟩ (.cast sh2.id)).isOk
  -- Creature spell (Grizzly Bears) is still legal!
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let allowsCreature := (g1.apply ⟨0⟩ (.cast bear.id)).isOk
  blocksSecondNoncreature && allowsCreature

/-!
## 2199 — `Nexus of Fate`
-/

#guard (spgRuling 2199).comment.contains "Nexus of Fate"

/- Ruling 2199: Casting Nexus of Fate grants an extra turn AND shuffles Nexus
of Fate into its owner's library instead of putting it into the graveyard;
discarding Nexus of Fate from hand also shuffles it into library instead of graveyard. -/
#guard
  let g0 := addToHand (withBlueMana spgMain ⟨0⟩ 7) nexusOfFate ⟨0⟩
  let nf := handCardNamed g0 ⟨0⟩ "Nexus of Fate"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nf.id)) ⟨0⟩ .pay) 20
  let castShuffled := g1.extraTurns.any (·.player == ⟨0⟩) &&
    !inGraveyard g1 ⟨0⟩ "Nexus of Fate" &&
    (g1.player ⟨0⟩).library.any fun id => (g1.findObject? id).any (·.name == "Nexus of Fate")
  -- Discarding Nexus of Fate also shuffles it into library instead of graveyard
  let gD0 := addToHand spgMain nexusOfFate ⟨0⟩
  let nfD := handCardNamed gD0 ⟨0⟩ "Nexus of Fate"
  let gD1 := Idle.settle (gD0.discardFromHand ⟨0⟩ nfD.id) 20
  let discardShuffled := !inGraveyard gD1 ⟨0⟩ "Nexus of Fate" &&
    (gD1.player ⟨0⟩).library.any fun id => (gD1.findObject? id).any (·.name == "Nexus of Fate")
  castShuffled && discardShuffled

/-!
## 2200–2203 — `Paradox Haze`
-/

#guard (spgRuling 2200).comment.contains "upkeep"

/- Rulings 2200–2203: Paradox Haze enchanting Player 0 triggers only at the
beginning of Player 0's first upkeep each turn, creating one additional upkeep
step after it — so an upkeep trigger ("At the beginning of your upkeep, you gain 1 life")
fires TWICE per turn, not infinitely. -/
#guard
  let upkeepGain := fromOracle ["Upkeep Well", "{1}", "Artifact", "At the beginning of your upkeep, you gain 1 life."]
  let g0 := addPermanent (addPermanent spgMain paradoxHaze ⟨0⟩ ⟨0⟩) upkeepGain ⟨0⟩ ⟨0⟩
  let ph := namedPermanent g0 "Paradox Haze"
  let g0 := g0.attachAuraToPlayer ph ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  -- Advance past this turn and Player 1's turn to Player 0's next precombatMain
  let gNextP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gNextP0 := skipTo (skipTo gNextP1 .end 40) .precombatMain 80
  (gNextP0.player ⟨0⟩).life == life0 + 2

/-!
## 2204–2208 — `Magus of the Moon`
-/

#guard (spgRuling 2204).comment.contains "nonbasic land"

/- Rulings 2204–2208: Magus of the Moon turns nonbasic lands (e.g. Secluded
Courtyard) into Mountains with intrinsic `{T}: Add {R}` and removes their
printed abilities, while basic lands (e.g. Plains) remain unaffected. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent spgMain magusOfTheMoon ⟨0⟩ ⟨0⟩)
    secludedCourtyard ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let sc := namedPermanent g0 "Secluded Courtyard"
  let pl := namedPermanent g0 "Plains"
  let scIsMountain := g0.hasSubtype sc .mountain && !(g0.apply ⟨0⟩ (.tapForMana sc.id .colorless)).isOk
  let gTapR := mustApply g0 ⟨0⟩ (.tapForMana sc.id (.colored .red))
  let tapsForRed := (gTapR.player ⟨0⟩).manaPool.get (.colored .red) == 1
  let plainsUnchanged := g0.hasSubtype pl .plains && !g0.hasSubtype pl .mountain
  scIsMountain && tapsForRed && plainsUnchanged

/-!
## 2209 — `Burgeoning`
-/

#guard (spgRuling 2209).comment.contains "land"

/- Ruling 2209: Whenever an opponent plays a land, Burgeoning triggers and lets
you put a land card from your hand onto the battlefield. -/
#guard
  let g0 := addPermanent (addToHand spgMain forest ⟨0⟩) burgeoning ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gP1 := addToHand gP1 mountain ⟨1⟩
  let mtn := handCardNamed gP1 ⟨1⟩ "Mountain"
  let g1 := mustApply gP1 ⟨1⟩ (.playLand mtn.id)
  -- Burgeoning triggers for Player 0; resolve trigger and choose Forest from hand
  let g2 := passBoth g1
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 20
  (g3.permanentsOf ⟨0⟩).any (·.name == "Forest")

/-!
## 2210 — `Mistbind Clique`
-/

#guard (spgRuling 2210).comment.contains "Champion"

/- Ruling 2210: Mistbind Clique entering champions another Faerie you control,
exiling it and triggering to tap all lands target player controls; when Mistbind
Clique leaves the battlefield, the championed Faerie returns via its leaves trigger. -/
#guard
  let faerie := fromOracle ["Test Faerie", "{U}", "Creature — Faerie", "1/1"]
  let murder := fromOracle ["Murder Clique", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent (addPermanent (addPermanent spgMain faerie ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (withBlueMana (withBlackMana g0 ⟨0⟩ 2) ⟨0⟩ 4) mistbindClique ⟨0⟩) murder ⟨0⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mistbind Clique"
  -- Cast Mistbind Clique -> resolve spell -> resolve Champion ETB trigger -> accept and exile Test Faerie
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay))
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g2 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => mustApply g2 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g2
  -- "When a Faerie is championed with this creature, tap all lands target player controls" triggers!
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := Idle.settle g3 20
  let tappedOppLands :=
    (g4.permanentsOf ⟨1⟩).all (fun o => !g4.isLand o || o.status.tapped) &&
    !onBattlefield g4 "Test Faerie" &&
    (g4.zoneObjects .exile).any (·.name == "Test Faerie")
  -- Destroy Mistbind Clique -> LTB champion trigger returns Test Faerie to the battlefield!
  let clique := namedPermanent g4 "Mistbind Clique"
  let murd := handCardNamed g4 ⟨0⟩ "Murder Clique"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ murd.id (.permanent clique.id)) ⟨0⟩ .pay) 20
  let returnedFaerie := onBattlefield g5 "Test Faerie" && !onBattlefield g5 "Mistbind Clique"
  tappedOppLands && returnedFaerie

/-!
## 2228–2233 — `Painter's Servant`
-/

#guard (spgRuling 2228).comment.contains "every card in every game zone"

/- Rulings 2228–2233: Painter's Servant chooses a color (blue) on entry; all
cards/permanents/spells everywhere (including colorless artifacts and green
creatures in hand/battlefield/graveyard) become blue in addition to their other colors. -/
#guard
  let g0 := addPermanent (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4) paintersServant ⟨0⟩)
    grizzlyBears ⟨0⟩) manaCrypt ⟨0⟩ ⟨0⟩
  let ps := handCardNamed g0 ⟨0⟩ "Painter's Servant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1) -- blue
  let crypt := namedPermanent g2 "Mana Crypt"
  let bearHand := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let psObj := namedPermanent g2 "Painter's Servant"
  (g2.colors crypt).contains .blue &&
    (g2.colors bearHand).contains .blue && (g2.colors bearHand).contains .green &&
    (g2.colors psObj).contains .blue

/-!
## 2256–2262 — `Sylvan Library`
-/

#guard (spgRuling 2256).comment.contains "normal draw"

private def runUntilSylvanChoice (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => g
    | _ => runUntilSylvanChoice (applyIdle g) n

/- Rulings 2256–2262: At the beginning of your draw step (after your normal draw),
Sylvan Library lets you draw 2 additional cards, choose 2 cards drawn this turn,
and for each either pay 4 life or put it back on top of your library. -/
#guard
  let g0 := addPermanent spgMain sylvanLibrary ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  -- Advance to Player 0's next draw step where Sylvan Library's trigger resolves
  let gDraw := runUntilSylvanChoice (skipTo gP1 .end 40) 80
  let life0 := (gDraw.player ⟨0⟩).life
  let hand0 := handSize gDraw ⟨0⟩
  -- Accept drawing 2 additional cards
  let g1 := mustApply gDraw ⟨0⟩ .accept
  let handAfterDraw := handSize g1 ⟨0⟩
  -- Choose 2 of the cards drawn this turn; pay 4 life for card 1, decline (put on top) for card 2
  let cands := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (cands.extract 0 2))
  let g3 := mustApply g2 ⟨0⟩ .accept   -- pay 4 life for first card
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .decline) 20 -- put second card on top of library
  handAfterDraw == hand0 + 2 &&
    (g4.player ⟨0⟩).life == life0 - 4 &&
    handSize g4 ⟨0⟩ == handAfterDraw - 1

/-!
## 2265–2274 — `Codie, Vociferous Codex`
-/

#guard (spgRuling 2266).comment.contains "permanent spell"
#guard (spgRuling 2268).comment.contains "mana ability"
#guard (spgRuling 2270).comment.contains "not cast immediately"

/- Rulings 2266–2270:
- While you control Codie, you can't cast permanent spells (e.g. Grizzly Bears),
  but you CAN cast instants/sorceries (e.g. Divination).
- Codie's `{4}, {T}` is a mana ability that adds `{W}{U}{B}{R}{G}` and sets up
  the delayed trigger for the next spell you cast this turn: when you cast a 3-MV
  sorcery, Codie exiles from library until an instant/sorcery with MV < 3 (Shock),
  granting permission to cast it until end of turn without paying its mana cost. -/
#guard
  let div3 := fromOracle ["Three MV Sorcery", "{2}{U}", "Sorcery", "Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4)
    grizzlyBears ⟨0⟩) div3 ⟨0⟩) plains ⟨0⟩) codieVociferousCodex ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let cantCastPerm := !(g0.apply ⟨0⟩ (.cast bear.id)).isOk
  -- Activate Codie's {4}, {T} mana ability -> resolves immediately without using stack!
  let codie := namedPermanent g0 "Codie, Vociferous Codex"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility codie.id 0
    #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green])
  let manaAddedImmediate := g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.total == 5
  -- Cast 3-MV sorcery -> Codie's delayed trigger resolves BEFORE it, exiling Bear + Shock,
  -- bottoming Bear and leaving Shock in exile playable for free until end of turn!
  let d3 := handCardNamed g1 ⟨0⟩ "Three MV Sorcery"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast d3.id)) ⟨0⟩ .pay) 30
  let exShock? := (g2.zoneObjects .exile).find? (·.name == "Shock")
  let shockFreeInExile := exShock?.any fun o =>
    (g2.activePlayPermissions o).any (·.withoutManaCost)
  cantCastPerm && manaAddedImmediate && shockFreeInExile

/-!
## 2275–2283 — `Library of Leng`
-/

#guard (spgRuling 2276).comment.contains "as a cost"
#guard (spgRuling 2282).comment.contains "on the library instead"

/- Rulings 2276 & 2282: While you control Library of Leng, discarding a card to
a spell/ability effect offers a CR 616.1 choice to put it on top of your library
instead of into your graveyard, whereas discarding as a cost goes straight to graveyard. -/
#guard
  let discEff := fromOracle ["Discard One Test", "{B}", "Sorcery", "Discard a card."]
  let looter := fromOracle ["Looter Test", "{1}", "Artifact", "{T}, Discard a card: Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (withBlackMana spgMain ⟨0⟩ 4) discEff ⟨0⟩)
    grizzlyBears ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let de := handCardNamed g0 ⟨0⟩ "Discard One Test"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast de.id)) ⟨0⟩ .pay)
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g1b := mustApply g1 ⟨0⟩ (.discard bear.id)
  -- Effect discard triggers Library of Leng replacement choice!
  let lengRid? := match g1b.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .discardToLibraryTop
    | _ => none
  let lengOffered := lengRid?.isSome
  let g2 := match lengRid? with
    | some rid => Idle.settle (mustApply g1b ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1b
  let onLibraryTop := !inGraveyard g2 ⟨0⟩ "Grizzly Bears" &&
    (g2.player ⟨0⟩).library.back?.any fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
  -- Cost discard does NOT trigger Library of Leng (goes straight to graveyard)
  let gC0 := addPermanent (addPermanent (addToHand spgMain hillGiant ⟨0⟩)
    looter ⟨0⟩ ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let lt := namedPermanent gC0 "Looter Test"
  let hg := handCardNamed gC0 ⟨0⟩ "Hill Giant"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.activate lt.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])
  let noLengPrompt := match gC1.pending with | .chooseReplacement .. => false | _ => true
  let gC2 := Idle.settle gC1 20
  let costWentToGy := inGraveyard gC2 ⟨0⟩ "Hill Giant"
  lengOffered && onLibraryTop && noLengPrompt && costWentToGy

/-!
## 2287–2288 — `Flesh Duplicate`
-/

#guard (spgRuling 2287).comment.contains "Vanishing N"

/- Rulings 2287–2288: Flesh Duplicate enters as a copy of Hill Giant with
vanishing 3 (3 time counters), removes 1 time counter on each of your upkeeps,
and sacrifices itself when the last time counter is removed. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 4) fleshDuplicate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let fd := handCardNamed g0 ⟨0⟩ "Flesh Duplicate"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fd.id)) ⟨0⟩ .pay)
  let copyRid? := match g1.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .entersAsCopy && r.grantor == some hg.id
    | _ => none
  let g3 := match copyRid? with
    | some rid => Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1
  let dup? := (g3.permanentsOf ⟨0⟩).find? (·.name == "Hill Giant")
  let copiedWith3Time := dup?.any fun o =>
    o.status.counterCount .time == 3 && g3.power o == 3 && g3.toughness o == 3
  -- Advance 3 of Player 0's upkeeps -> 3 -> 2 -> 1 -> 0 -> sacrificed!
  let nextP0Main (g : Game) : Game :=
    let g1 := skipTo (skipTo g .end 40) .precombatMain 60
    skipTo (skipTo g1 .end 40) .precombatMain 60
  let gU1 := nextP0Main g3
  let t2 := (gU1.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 2
  let gU2 := nextP0Main gU1
  let t1 := (gU2.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 1
  let gU3 := nextP0Main gU2
  let sacAfter3 := !(gU3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant") &&
    !(gU3.player ⟨0⟩).graveyard.isEmpty
  copiedWith3Time && t2 && t1 && sacAfter3

/-!
## 2289 — `Consign to Memory`
-/

#guard (spgRuling 2289).comment.contains "Replicate"

/- Ruling 2289: Consign to Memory can counter a colorless spell (e.g. Mana Crypt)
or a triggered ability, and supports Replicate {1}. -/
#guard
  let g0 := addToHand (addToHand (withBlueMana spgMain ⟨1⟩ 3) manaCrypt ⟨0⟩) consignToMemory ⟨1⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mana Crypt"
  let ctm := handCardNamed g0 ⟨1⟩ "Consign to Memory"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pass
  let mcStack := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨1⟩ (.cast ctm.id)
  let g2 := mustApply g2 ⟨1⟩ .decline -- decline Replicate
  let g2 := mustApply g2 ⟨1⟩ (.target (.card mcStack))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
  !onBattlefield g3 "Mana Crypt" && inGraveyard g3 ⟨0⟩ "Mana Crypt"

/-!
## 2305–2309 — `Necrodominance`
-/

#guard (spgRuling 2305).comment.contains "maximum hand size"
#guard (spgRuling 2307).comment.contains "never put into your graveyard"
#guard (spgRuling 2308).comment.contains "destroyed by a spell you own"

private def runUntilNecroPayLife (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.payLifeAmount ..)) => g
    | _ => runUntilNecroPayLife (applyIdle g) n

/- Rulings 2305–2309:
- Necrodominance sets your maximum hand size to 5 and skips your draw step.
- At the beginning of your end step, you may pay any amount of life (3) to draw 3 cards.
- If a card or token would be put into your graveyard from anywhere (including
  Necrodominance itself when destroyed by your own spell), Necrodominance is exiled
  and then your spell goes to your graveyard normally (ruling 2308). -/
#guard
  let disench := fromOracle ["Disenchant Test", "{1}{W}", "Instant", "Destroy target artifact or enchantment."]
  let g0 := addPermanent spgMain necrodominance ⟨0⟩ ⟨0⟩
  let maxFive := g0.effectiveMaxHandSize ⟨0⟩ == some 5
  -- Advance to Player 0's end step -> Necrodominance prompts payLifeAmount
  let gEnd := runUntilNecroPayLife g0 60
  let life0 := (gEnd.player ⟨0⟩).life
  let hand0 := handSize gEnd ⟨0⟩
  let gPaid := Idle.settle (mustApply gEnd ⟨0⟩ (.chooseMode 3)) 20
  let drewThree := (gPaid.player ⟨0⟩).life == life0 - 3 && handSize gPaid ⟨0⟩ == hand0 + 3
  -- Advance to Player 0's next precombat main: draw step was skipped (no normal draw!)
  let gP1Main := skipTo (skipTo gPaid .end 40) .precombatMain 60
  let handBeforeSkip := handSize gP1Main ⟨0⟩
  let gP0Next := skipTo (skipTo gP1Main .end 40) .precombatMain 60
  let skippedDraw := handSize gP0Next ⟨0⟩ == handBeforeSkip
  -- Destroy Necrodominance with own Disenchant (ruling 2308): Necrodominance is exiled,
  -- then Disenchant goes to graveyard normally!
  let gD0 := addToHand (withWhiteMana gP0Next ⟨0⟩ 3) disench ⟨0⟩
  let nec := namedPermanent gD0 "Necrodominance"
  let dis := handCardNamed gD0 ⟨0⟩ "Disenchant Test"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ dis.id (.permanent nec.id)) ⟨0⟩ .pay) 20
  let ruling2308Ok := !onBattlefield gD1 "Necrodominance" &&
    (gD1.zoneObjects .exile).any (·.name == "Necrodominance") &&
    inGraveyard gD1 ⟨0⟩ "Disenchant Test"
  maxFive && drewThree && skippedDraw && ruling2308Ok

end Mtg.Engine.SpgRulingTests.Part4
