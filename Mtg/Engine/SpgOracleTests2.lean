import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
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
