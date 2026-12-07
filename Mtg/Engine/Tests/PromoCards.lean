import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Promo Cards (PRM)

End-to-end runtime gameplay tests for unruled PRM cards and set mechanics:
- `Gran-Gran`: tap-to-loot trigger and noncreature spell `{1}` cost reduction with ≥ 3 Lessons
- `Super Shredder`: menace and +1/+1 counter whenever another permanent leaves the battlefield
- `Behold the Sinister Six!`: reanimating up to six creature cards with different names
- `Unlucky Cabbage Merchant`: ETB Food token and optional basic-land search / bottom-of-library
  trigger on sacrificing a Food (accept, decline, and fail-to-find)
- `Courier of Comestibles`: ETB optional Food search with fallback Food token on decline or
  fail-to-find (and no token when a Food is put into hand)
- `Sokka, Bold Boomeranger`: ETB discard up to two cards then draw that many (0, 1, or 2), and
  +1/+1 counter trigger when casting an artifact or Lesson spell
- Catalog verification for all 13 newly defined PRM cards and all 16 reused reprints.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def prmTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Gran-Gran` — tap-to-loot and Lesson threshold cost reduction -/

#guard
  let lessonCard := fromOracle ["Study Lesson", "{2}{U}", "Sorcery — Lesson", "Draw a card."]
  -- Tap trigger (via attacking): draws 1 card, then discards 1 card
  let g0 := addPermanent (addToHand prmTestMain mountain ⟨0⟩) granGran ⟨0⟩ ⟨0⟩
  let ggId := (namedPermanent g0 "Gran-Gran").id
  let gAtk := passBoth (mustApply (passBoth (skipTo g0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[ggId]))
  -- Trigger resolves: P0 drew 1 card (now 2 in hand), prompted to discard 1
  let discId := (gAtk.player ⟨0⟩).hand[0]!
  let gLooted := Idle.settle (mustApply gAtk ⟨0⟩ (.discard discId)) 20
  let lootOk := handSize gLooted ⟨0⟩ == 1 && (gLooted.player ⟨0⟩).graveyard.size == 1
  -- Noncreature spell cost reduction: 2 Lessons -> NO discount ({2}{R} cannot cast with {1}{R});
  -- 3 Lessons -> {1} discount ({2}{R} casts for {1}{R}); creature spells NOT discounted!
  let g2L := addPermanent (addToGraveyard (addToGraveyard (withRedMana prmTestMain ⟨0⟩ 2)
    lessonCard ⟨0⟩) lessonCard ⟨0⟩) granGran ⟨0⟩ ⟨0⟩
  let g2L := addToHand g2L spicyOatmealPizza ⟨0⟩
  let pizza2 := handCardNamed g2L ⟨0⟩ "Spicy Oatmeal Pizza"
  let noDiscountAt2 := (mustApply (mustApply g2L ⟨0⟩ (.cast pizza2.id)) ⟨0⟩ .pay).stack.isEmpty
  let g3L := addToGraveyard g2L lessonCard ⟨0⟩
  let pizza3 := handCardNamed g3L ⟨0⟩ "Spicy Oatmeal Pizza"
  let g3Cast := Idle.settle (mustApply (passBoth (mustApply (mustApply g3L ⟨0⟩ (.cast pizza3.id)) ⟨0⟩ .pay))
    ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let discountedAt3 := onBattlefield g3Cast "Spicy Oatmeal Pizza" && (g3Cast.player ⟨1⟩).life == 16
  let bear3L := fromOracle ["Three Mana Bear", "{2}{G}", "Creature — Bear", "2/2"]
  let gCre := addToHand (addToGraveyard (addToGraveyard (addToGraveyard
    (addPermanent (withGreenMana prmTestMain ⟨0⟩ 2) granGran ⟨0⟩ ⟨0⟩)
    lessonCard ⟨0⟩) lessonCard ⟨0⟩) lessonCard ⟨0⟩) bear3L ⟨0⟩
  let b3 := handCardNamed gCre ⟨0⟩ "Three Mana Bear"
  let creatureNotDiscounted := (mustApply (mustApply gCre ⟨0⟩ (.cast b3.id)) ⟨0⟩ .pay).stack.isEmpty
  lootOk && noDiscountAt2 && discountedAt3 && creatureNotDiscounted

/-! ### 2. `Super Shredder` — +1/+1 counter when another permanent leaves -/

#guard
  let g0 := addPermanent (addPermanent (withRedMana prmTestMain ⟨0⟩ 1)
    superShredder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 shock ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bear.id)) ⟨0⟩ .pay) 20
  let ss1 := namedPermanent g1 "Super Shredder"
  let oppLeaveTriggered := (g1.currentKeywords ss1).any (· == Keyword.menace) &&
    ss1.status.counterCount .plusOnePlusOne == 1 && g1.power ss1 == 2 && g1.toughness ss1 == 2
  -- Leaving itself does NOT put a counter on Super Shredder
  let g2 := Idle.settle ((g1.move ss1.id (.graveyard ⟨0⟩) none).1.receivePriority ⟨0⟩) 10
  oppLeaveTriggered && !onBattlefield g2 "Super Shredder" && inGraveyard g2 ⟨0⟩ "Super Shredder"

/-! ### 3. `Behold the Sinister Six!` — up to six creatures with different names -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addToHand (withBlackMana prmTestMain ⟨0⟩ 7) beholdTheSinisterSix ⟨0⟩)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) llanowarElves ⟨0⟩
  let bss := handCardNamed g0 ⟨0⟩ "Behold the Sinister Six!"
  let bearsGy := (g0.player ⟨0⟩).graveyard.filter (fun id => (g0.object! id).name == "Grizzly Bears")
  let giantGy := graveyardCard g0 ⟨0⟩ "Hill Giant"
  let elfGy := graveyardCard g0 ⟨0⟩ "Llanowar Elves"
  let gProp := mustApply g0 ⟨0⟩ (.cast bss.id)
  -- Duplicate names (two Grizzly Bears) must be rejected!
  let dupRejected := !(gProp.apply ⟨0⟩ (.targets #[.card bearsGy[0]!, .card bearsGy[1]!])).isOk
  -- Distinct names (Grizzly Bears + Hill Giant + Llanowar Elves) all return to the battlefield!
  let gDone := Idle.settle (mustApply (mustApply gProp ⟨0⟩
    (.targets #[.card bearsGy[0]!, .card giantGy.id, .card elfGy.id])) ⟨0⟩ .pay) 30
  dupRejected && onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Hill Giant" &&
    onBattlefield gDone "Llanowar Elves" && inGraveyard gDone ⟨0⟩ "Grizzly Bears"

/-! ### 4. `Unlucky Cabbage Merchant` — ETB Food, accept / decline / fail-to-find -/

#guard
  -- Cast Merchant -> ETB creates Food token
  let g0 := addToHand (withGreenMana prmTestMain ⟨0⟩ 4) unluckyCabbageMerchant ⟨0⟩
  let ucm := handCardNamed g0 ⟨0⟩ "Unlucky Cabbage Merchant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ucm.id)) ⟨0⟩ .pay) 20
  let foodOpt := (g1.permanentsOf ⟨0⟩).find? (fun o => g1.hasSubtype o .food && o.printed.isToken)
  let etbFoodOk := foodOpt.isSome
  let food := foodOpt.get!
  -- Branch A: Decline optional search -> Merchant stays on battlefield, gain 3 life from Food
  let gDec0 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gDec1 := Idle.settle (mustApply gDec0 ⟨0⟩ .decline) 20
  let declineOk := onBattlefield gDec1 "Unlucky Cabbage Merchant" && (gDec1.player ⟨0⟩).life == 23
  -- Branch B: Accept and find a basic Forest -> Forest enters tapped, Merchant goes to bottom & shuffles
  let gAcc0 := addToLibraryTop (emptyLibrary g1 ⟨0⟩) forest ⟨0⟩
  let gAcc1 := passBoth (mustApply (mustApply gAcc0 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gAcc2 := mustApply gAcc1 ⟨0⟩ .accept
  let forId := (gAcc2.player ⟨0⟩).library.find? (fun id => (gAcc2.object! id).name == "Forest") |>.get!
  let gAcc3 := Idle.settle (mustApply gAcc2 ⟨0⟩ (.choosePermanents #[forId])) 20
  let acceptFoundOk := onBattlefield gAcc3 "Forest" &&
    (namedPermanent gAcc3 "Forest").status.tapped &&
    !onBattlefield gAcc3 "Unlucky Cabbage Merchant" &&
    (gAcc3.player ⟨0⟩).library.any (fun id => (gAcc3.object! id).name == "Unlucky Cabbage Merchant") &&
    (gAcc3.player ⟨0⟩).life == 23
  -- Branch C: Accept with NO basic lands in library (fail to find) -> Merchant STILL goes to library & shuffles!
  let gFtf0 := addToLibraryTop (emptyLibrary g1 ⟨0⟩) shock ⟨0⟩
  let gFtf1 := passBoth (mustApply (mustApply gFtf0 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gFtf2 := mustApply gFtf1 ⟨0⟩ .accept
  let gFtf3 := Idle.settle (mustApply gFtf2 ⟨0⟩ .decline) 20
  let failToFindOk := !onBattlefield gFtf3 "Unlucky Cabbage Merchant" &&
    (gFtf3.player ⟨0⟩).library.any (fun id => (gFtf3.object! id).name == "Unlucky Cabbage Merchant") &&
    (gFtf3.player ⟨0⟩).life == 23
  etbFoodOk && declineOk && acceptFoundOk && failToFindOk

/-! ### 5. `Courier of Comestibles` — Food search vs. fallback Food token -/

#guard
  let baseG := addToHand (withGreenMana prmTestMain ⟨0⟩ 2) courierOfComestibles ⟨0⟩
  let cc := handCardNamed baseG ⟨0⟩ "Courier of Comestibles"
  -- Branch A: Find Spicy Oatmeal Pizza (a Food card) -> put into hand, NO Food token created!
  let gFound0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) spicyOatmealPizza ⟨0⟩
  let gFound1 := passBoth (passBoth (mustApply (mustApply gFound0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gFound2 := mustApply gFound1 ⟨0⟩ .accept
  let sopId := (gFound2.player ⟨0⟩).library.find? (fun id => (gFound2.object! id).name == "Spicy Oatmeal Pizza") |>.get!
  let gFound3 := Idle.settle (mustApply gFound2 ⟨0⟩ (.choosePermanents #[sopId])) 20
  let foundNoToken := (gFound3.handObjects ⟨0⟩).any (·.name == "Spicy Oatmeal Pizza") &&
    !(gFound3.permanentsOf ⟨0⟩).any (fun o => gFound3.hasSubtype o .food && o.printed.isToken)
  -- Branch B: Decline optional search -> creates a Food token!
  let gDec0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) spicyOatmealPizza ⟨0⟩
  let gDec1 := passBoth (passBoth (mustApply (mustApply gDec0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gDec2 := Idle.settle (mustApply gDec1 ⟨0⟩ .decline) 20
  let declineMakesToken := !(gDec2.handObjects ⟨0⟩).any (·.name == "Spicy Oatmeal Pizza") &&
    (gDec2.permanentsOf ⟨0⟩).any (fun o => gDec2.hasSubtype o .food && o.printed.isToken)
  -- Branch C: Accept and fail to find (no Food in library) -> creates a Food token!
  let gFtf0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) shock ⟨0⟩
  let gFtf1 := passBoth (passBoth (mustApply (mustApply gFtf0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gFtf2 := mustApply gFtf1 ⟨0⟩ .accept
  let gFtf3 := Idle.settle (mustApply gFtf2 ⟨0⟩ .decline) 20
  let failToFindMakesToken :=
    (gFtf3.permanentsOf ⟨0⟩).any (fun o => gFtf3.hasSubtype o .food && o.printed.isToken)
  foundNoToken && declineMakesToken && failToFindMakesToken

/-! ### 6. `Sokka, Bold Boomeranger` — up-to-2 rummage & artifact/Lesson cast trigger -/

#guard
  let lessonSpell := fromOracle ["Boomerang Lesson", "{R}", "Sorcery — Lesson", "You gain 1 life."]
  let cheapArtifact := fromOracle ["Tiny Bauble", "{1}", "Artifact"]
  let g0 := addToHand (addToHand (addToHand (withBlueMana (withRedMana prmTestMain ⟨0⟩ 4) ⟨0⟩ 1)
    sokkaBoldBoomeranger ⟨0⟩) mountain ⟨0⟩) island ⟨0⟩
  let sokka := handCardNamed g0 ⟨0⟩ "Sokka, Bold Boomeranger"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let isl := handCardNamed g0 ⟨0⟩ "Island"
  let gEtb := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sokka.id)) ⟨0⟩ .pay))
  -- Discard 2 -> draws 2 (still 2 cards in hand, both Mountain & Island in graveyard)
  let gD2 := Idle.settle (mustApply gEtb ⟨0⟩ (.choosePermanents #[mtn.id, isl.id])) 20
  let disc2Ok := handSize gD2 ⟨0⟩ == 2 && inGraveyard gD2 ⟨0⟩ "Mountain" && inGraveyard gD2 ⟨0⟩ "Island"
  -- Discard 0 -> draws 0 (both Mountain & Island stay in hand)
  let gD0 := Idle.settle (mustApply gEtb ⟨0⟩ .decline) 20
  let disc0Ok := handSize gD0 ⟨0⟩ == 2 && !inGraveyard gD0 ⟨0⟩ "Mountain" && !inGraveyard gD0 ⟨0⟩ "Island"
  -- Cast an artifact, a Lesson, and a non-artifact non-Lesson (Shock): Sokka gets 2 +1/+1 counters!
  let gCast0 := addToHand (addToHand (addToHand gD0 cheapArtifact ⟨0⟩) lessonSpell ⟨0⟩) shock ⟨0⟩
  let bauble := handCardNamed gCast0 ⟨0⟩ "Tiny Bauble"
  let lesson := handCardNamed gCast0 ⟨0⟩ "Boomerang Lesson"
  let sh := handCardNamed gCast0 ⟨0⟩ "Shock"
  let gCast1 := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast bauble.id)) ⟨0⟩ .pay) 20
  let gCast2 := Idle.settle (mustApply (mustApply gCast1 ⟨0⟩ (.cast lesson.id)) ⟨0⟩ .pay) 20
  let gCast3 := Idle.settle (mustApply (proposeTargeted gCast2 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let sk := namedPermanent gCast3 "Sokka, Bold Boomeranger"
  let castTriggersOk := sk.status.counterCount .plusOnePlusOne == 2 && gCast3.power sk == 3 && gCast3.toughness sk == 3
  disc2Ok && disc0Ok && castTriggersOk

/-! ### 7. All 13 newly defined PRM cards & all 16 reused reprints catalog verification -/

#guard
  let newPrmCards : Array CardDef := #[
    amazingSpiderMan, peterParker, granGran, superShredder,
    beholdTheSinisterSix, dayOfBlackSun, irohGrandLotus, jJonahJameson,
    kataraTheFearless, spicyOatmealPizza, unluckyCabbageMerchant,
    courierOfComestibles, sokkaBoldBoomeranger
  ]
  let reprintedPrmCards : Array CardDef := #[
    anUnexpectedParty, echoPerceptiveProdigy, lokiGodOfMischief, bilboLuckwearer,
    lightningBolt, misterFantasticReedRichards, shuriWakandanInventor,
    captainAmericaLivingLegend, darkDeed, riddlesInTheDark,
    elektraDaughterOfTheHand, woodElves, quicksilverBrashBlur,
    tomBertAndWilliam, hellcatUndyingVigilante, tigraFelineFury
  ]
  newPrmCards.size == 13 && reprintedPrmCards.size == 16 && prmCards.size == 29 &&
    newPrmCards.all (fun c => c.modellingError?.isNone && prmCards.any (·.name == c.name)) &&
    reprintedPrmCards.all (fun c => c.modellingError?.isNone && prmCards.any (·.name == c.name))

end Mtg.Engine.Tests
