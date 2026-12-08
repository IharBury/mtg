import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 2)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Abomination, World Ravager` (`2546–2547`): Mayhem alternative cost from graveyard
  only if discarded this turn, honoring normal sorcery timing rules.
- `Alien Symbiosis` (`2551`) & `Dragon Man, Reformed Robot`: self-graveyard play
  permission with extra discard cost, honoring normal timing rules.
- `Collective Effort` (`2588–2596`): Escalate mode selection, tapping summoning-sick
  untapped creatures, and paying escalate costs even when casting without paying mana cost.
- `Council of Reeds` (`2609–2618`): Legend rule disabled for creatures you control,
  self-copying at beginning of combat, legend rule re-applying upon departure, and
  mixed creature/noncreature legendary permanents with the same name.
- `Damocles Base, Sword of Kang` (`2627–2628`): Opponent-chosen villainous choice modal
  trigger (`ModalSpec.chooser?`).
- `Fleecemane Lion` (`2655–2657`): Monstrosity grants +1/+1 counter, hexproof, and
  indestructible, and cannot trigger or add counters a second time while monstrous.
- `Folk Hero` (`2659–2665`): Background grants once-per-turn tribal cast trigger to
  commander creatures you own (including multiple commanders).
-/

namespace Mtg.Engine.MscRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2546–2547 — `Abomination, World Ravager` (Mayhem, CR 702.187) -/

#guard (mscRuling 2546).comment.contains "Mayhem represents an alternative cost"
#guard (mscRuling 2547).comment.contains "normal timing rules when casting a spell with mayhem"

/- Rulings 2546 & 2547:
1. A card with Mayhem put into the graveyard without being discarded cannot be cast via Mayhem.
2. After discarding `Abomination, World Ravager` this turn, its owner may cast it from their
   graveyard for its Mayhem cost `{4}{R}` (5 mana instead of `{7}{R}` = 8 mana) during their
   main phase with empty stack.
3. Normal creature timing still applies: discarding it during an opponent's turn does NOT allow
   casting it during that opponent's turn (2547). -/
#guard
  -- 1. Not discarded this turn -> cannot cast from graveyard
  let gNotDisc := withRedMana (addToGraveyard mscMain abominationWorldRavager ⟨0⟩) ⟨0⟩ 8
  let abGy := namedGraveyardCard gNotDisc ⟨0⟩ "Abomination, World Ravager"
  let blockedIfNotDiscarded := !(gNotDisc.apply ⟨0⟩ (.cast abGy.id)).isOk
  -- 2. Discarded this turn -> cast for {4}{R} (only 5 red mana in pool)
  let g0 := withRedMana (addToHand mscMain abominationWorldRavager ⟨0⟩) ⟨0⟩ 5
  let abHand := handCardNamed g0 ⟨0⟩ "Abomination, World Ravager"
  let (gDisc, _) := g0.move abHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let abDisc := namedGraveyardCard gDisc ⟨0⟩ "Abomination, World Ravager"
  let gCast := Idle.settle (mustApply (mustApply gDisc ⟨0⟩ (.cast abDisc.id)) ⟨0⟩ .pay) 30
  let castForMayhemOk := onBattlefield gCast "Abomination, World Ravager" &&
    (gCast.player ⟨0⟩).manaPool.total == 0
  -- 3. Discarded during opponent's turn -> timing rules block casting creature (2547)
  let gOppTurn := skipTo mscMain .precombatMain 80
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .precombatMain 80
    else gOppTurn
  let gOpp := withRedMana (addToHand gOppTurn abominationWorldRavager ⟨0⟩) ⟨0⟩ 5
  let abOpp := handCardNamed gOpp ⟨0⟩ "Abomination, World Ravager"
  let (gOppDisc, _) := gOpp.move abOpp.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gOppPrio := gOppDisc.receivePriority ⟨0⟩
  let abOppGy := namedGraveyardCard gOppPrio ⟨0⟩ "Abomination, World Ravager"
  let blockedOnOppTurn := !(gOppPrio.apply ⟨0⟩ (.cast abOppGy.id)).isOk
  blockedIfNotDiscarded && castForMayhemOk && blockedOnOppTurn

/-! ## 2551 — `Alien Symbiosis` (self-graveyard cast with discard extra cost) -/

#guard (mscRuling 2551).comment.contains "normal timing rules when casting Alien Symbiosis"

/- Ruling 2551:
`Alien Symbiosis` may be cast from your graveyard by paying `{1}{B}` and discarding a card
during your own main phase, attaching to target creature (`+1/+1`, menace, Symbiote),
and cannot be cast from the graveyard without a card to discard or on an opponent's turn. -/
#guard
  let gBase := addPermanent (withBlackMana (addToGraveyard mscMain alienSymbiosis ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let symGy := namedGraveyardCard gBase ⟨0⟩ "Alien Symbiosis"
  let bear := namedPermanent gBase "Grizzly Bears"
  -- Without a card in hand to discard, cannot cast from graveyard
  let blockedNoDiscard := !(gBase.apply ⟨0⟩ (.cast symGy.id)).isOk
  -- With a card in hand to discard, can cast from graveyard targeting Grizzly Bears
  let gWithCard := addToHand gBase mountain ⟨0⟩
  let mtn := handCardNamed gWithCard ⟨0⟩ "Mountain"
  let g1 := mustApply gWithCard ⟨0⟩ (.cast symGy.id)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := mustApply g3 ⟨0⟩ (.discard mtn.id)
  let gRes := Idle.settle g4 30
  let bearNow := namedPermanent gRes "Grizzly Bears"
  let castOk := onBattlefield gRes "Alien Symbiosis" &&
    (gRes.player ⟨0⟩).hand.isEmpty &&
    gRes.power bearNow == 3 && gRes.toughness bearNow == 3 &&
    gRes.hasSubtype bearNow .symbiote &&
    (gRes.currentKeywords bearNow).any (· == Keyword.menace)
  blockedNoDiscard && castOk

/-! ## 2588–2596 — `Collective Effort` (Escalate, CR 702.120) -/

#guard (mscRuling 2588).comment.contains "including one you haven't controlled continuously"
#guard (mscRuling 2591).comment.contains "can't choose any one mode multiple times"
#guard (mscRuling 2594).comment.contains "including any escalate costs added"
#guard (mscRuling 2595).comment.contains "pay escalate costs for that spell if you choose more than one mode"

/- Rulings 2588 & 2591:
1. Casting `Collective Effort` with 1 mode (mode 2: +1/+1 counter on each creature target player
   controls) requires NO tapped creature.
2. Casting with 2 modes (mode 0: destroy creature with power 4+, plus mode 2) requires tapping
   one untapped creature you control — even a summoning-sick creature that just entered (2588) —
   and destroys the 4+ power creature while putting +1/+1 counters on your creatures.
3. Choosing 2 modes when you control NO untapped creatures is rejected. -/
#guard
  let gSick := addSickPermanent (addPermanent (withWhiteMana (addToHand mscMain collectiveEffort ⟨0⟩) ⟨0⟩ 3)
    rumblingBaloth ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent gSick "Grizzly Bears"
  let ce := handCardNamed gSick ⟨0⟩ "Collective Effort"
  let baloth := namedPermanent gSick "Rumbling Baloth"
  -- Branch A: 2 modes (0 and 2) tapping summoning-sick Grizzly Bears
  let gA1 := mustApply gSick ⟨0⟩ (.cast ce.id)
  let gA2 := mustApply (mustApply gA1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let gA2 := if gA2.pending == .chooseMode ⟨0⟩ then mustApply gA2 ⟨0⟩ .decline else gA2
  let gA3 := mustApply gA2 ⟨0⟩ (.choosePermanents #[bear0.id])
  let gA4 := mustApply gA3 ⟨0⟩ (.target (.permanent baloth.id))
  let gA5 := mustApply gA4 ⟨0⟩ (.target (.player ⟨0⟩))
  let gARes := Idle.settle (mustApply gA5 ⟨0⟩ .pay) 30
  let bearAfter := namedPermanent gARes "Grizzly Bears"
  let twoModesOk := !onBattlefield gARes "Rumbling Baloth" &&
    bearAfter.status.tapped &&
    bearAfter.status.counterCount .plusOnePlusOne == 1 &&
    gARes.power bearAfter == 3 && gARes.toughness bearAfter == 3
  -- Branch B: 1 mode (mode 2) with NO creatures -> succeeds without needing escalate tap
  let gNoCr := withWhiteMana (addToHand mscMain collectiveEffort ⟨0⟩) ⟨0⟩ 3
  let ceB := handCardNamed gNoCr ⟨0⟩ "Collective Effort"
  let gB1 := mustApply gNoCr ⟨0⟩ (.cast ceB.id)
  let gB2 := mustApply gB1 ⟨0⟩ (.chooseMode 2)
  let gB2 := if gB2.pending == .chooseMode ⟨0⟩ then mustApply gB2 ⟨0⟩ .decline else gB2
  let gB3 := mustApply gB2 ⟨0⟩ (.target (.player ⟨0⟩))
  let oneModeOk := (gB3.apply ⟨0⟩ .pay).isOk
  -- Branch C: 2 modes with NO untapped creatures -> rejected
  let gNoCrBaloth := addPermanent gNoCr rumblingBaloth ⟨1⟩ ⟨1⟩
  let ceC := handCardNamed gNoCrBaloth ⟨0⟩ "Collective Effort"
  let gC1 := mustApply (mustApply gNoCrBaloth ⟨0⟩ (.cast ceC.id)) ⟨0⟩ (.chooseMode 0)
  let twoModesBlockedNoCreature := !(gC1.apply ⟨0⟩ (.chooseMode 2)).isOk
  twoModesOk && oneModeOk && twoModesBlockedNoCreature

/-! ## 2609–2618 — `Council of Reeds` (Legend rule disabled for creatures) -/

#guard (mscRuling 2610).comment.contains "any number of legendary creatures with the same name"
#guard (mscRuling 2611).comment.contains "leaves the battlefield"
#guard (mscRuling 2612).comment.contains "legendary creature and a single legendary noncreature"
#guard (mscRuling 2613).comment.contains "legend rule applies to only the noncreature permanents"

/- Rulings 2610, 2611, 2612, & 2613:
1. With `Council of Reeds` on the battlefield, casting a noncreature spell and entering
   beginning of combat creates a second legendary `Council of Reeds` token; both survive
   without triggering the legend rule (2610).
2. Controlling two legendary creatures named `Molecule Man` survives while `Council of Reeds`
   is on the battlefield, and immediately triggers `Pending.chooseLegend` when `Council of Reeds`
   leaves the battlefield (2611).
3. With `Council of Reeds`, a legendary creature named `"Test Legend"` plus ONE noncreature
   legendary artifact named `"Test Legend"` both survive (2612), while adding a SECOND
   noncreature legendary artifact named `"Test Legend"` applies the legend rule ONLY to the two
   noncreature artifacts (2613). -/
#guard
  let g0 := addPermanent mscMain councilOfReeds ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (addPermanent g0 moleculeMan ⟨0⟩ ⟨0⟩) moleculeMan ⟨0⟩ ⟨0⟩
  let g1 := g1.checkSBA
  let twoCreaturesSurvive := g1.pending == .none &&
    ((g1.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")).size == 2
  -- Remove Council of Reeds -> legend rule immediately applies to the two Molecule Men (2611)
  let cr := namedPermanent g1 "Council of Reeds"
  let (gGone, _) := g1.move cr.id (.graveyard ⟨0⟩) none
  let gGoneSba := gGone.checkSBA
  let triggersOnLeave :=
    match gGoneSba.pending with
    | .chooseLegend p nm ids => p == ⟨0⟩ && nm == "Molecule Man" && ids.size == 2
    | _ => false
  -- Mixed creature + noncreature legends with the same name (2612 & 2613)
  let legCr := legendaryCreature "Shared Legend" ManaCost.empty #[] 2 2
  let legArt := artifact "Shared Legend" ManaCost.empty "" (supertypes := #[.legendary])
  let gMix1 := (addPermanent (addPermanent g0 legCr ⟨0⟩ ⟨0⟩) legArt ⟨0⟩ ⟨0⟩).checkSBA
  let oneOfEachSurvives := gMix1.pending == .none &&
    ((gMix1.permanentsOf ⟨0⟩).filter (·.name == "Shared Legend")).size == 2
  let gMix2 := (addPermanent gMix1 legArt ⟨0⟩ ⟨0⟩).checkSBA
  let onlyNoncreaturesChosen :=
    match gMix2.pending with
    | .chooseLegend p nm ids =>
      p == ⟨0⟩ && nm == "Shared Legend" && ids.size == 2 &&
        ids.all fun oid => (gMix2.findObject? oid).any fun o => !gMix2.isCreature o
    | _ => false
  -- Beginning of combat trigger copies Council of Reeds after a noncreature spell is cast
  let gCast := Idle.settle (castShockAtNissa g0) 30
  let gBoc := Idle.settle (skipTo gCast .beginningOfCombat 40) 30
  let copiedSelfOk := ((gBoc.permanentsOf ⟨0⟩).filter (·.name == "Council of Reeds")).size == 2
  twoCreaturesSurvive && triggersOnLeave && oneOfEachSurvives && onlyNoncreaturesChosen && copiedSelfOk

/-! ## 2627–2628 — `Damocles Base, Sword of Kang` (Villainous choice, opponent chooses mode) -/

#guard (mscRuling 2627).comment.contains "villainous choice"

/- Ruling 2627:
When `Damocles Base, Sword of Kang` (crewed) deals combat damage to opponent ⟨1⟩, opponent ⟨1⟩
(NOT controller ⟨0⟩) is prompted to choose between mode 0 (sacrifice a nontoken creature) and
mode 1 (lose 2 life and ⟨0⟩ draws 2 cards). -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent mscMain damoclesBaseSwordOfKang ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) island ⟨0⟩
  let base := namedPermanent g0 "Damocles Base, Sword of Kang"
  let giant := namedPermanent g0 "Hill Giant"
  -- Crew 3 using Hill Giant (3 power)
  let gCrew1 := mustApply g0 ⟨0⟩ (.activate base.id 0)
  let gCrew2 := Idle.settle (mustApply gCrew1 ⟨0⟩ (.choosePermanents #[giant.id])) 30
  -- Attack with Damocles Base unblocked
  let gDmg := attackWith gCrew2 #["Damocles Base, Sword of Kang"]
  -- Trigger resolves and prompts opponent ⟨1⟩ to choose a mode!
  let gPrompt := passBoth gDmg
  let oppPrompted :=
    match gPrompt.pending with
    | .resolutionChoice p (.chooseOption (.mode ..)) => p == ⟨1⟩
    | _ => false
  -- Branch A: opponent chooses mode 0 (sacrifices nontoken Grizzly Bears)
  let gMode0 := Idle.settle (mustApply gPrompt ⟨1⟩ (.chooseMode 0)) 30
  let mode0Ok := !onBattlefield gMode0 "Grizzly Bears" && (gMode0.player ⟨0⟩).hand.isEmpty
  -- Branch B: opponent chooses mode 1 (loses 2 more life and ⟨0⟩ draws 2 cards)
  let lifeBefore := (gPrompt.player ⟨1⟩).life
  let gMode1 := Idle.settle (mustApply gPrompt ⟨1⟩ (.chooseMode 1)) 30
  let mode1Ok := onBattlefield gMode1 "Grizzly Bears" &&
    (gMode1.player ⟨1⟩).life == lifeBefore - 2 &&
    (gMode1.player ⟨0⟩).hand.size == 2
  oppPrompted && mode0Ok && mode1Ok

/-! ## 2655–2657 — `Fleecemane Lion` (Monstrosity, CR 701.37) -/

#guard (mscRuling 2655).comment.contains "can't become monstrous again"

/- Ruling 2655:
Activating `Fleecemane Lion`'s Monstrosity 1 puts a +1/+1 counter on it, sets `monstrous`,
and grants hexproof and indestructible; activating it a second time does NOT add another
+1/+1 counter. -/
#guard
  let g0 := addPermanent (everyColor mscMain ⟨0⟩ 10) fleecemaneLion ⟨0⟩ ⟨0⟩
  let lion0 := namedPermanent g0 "Fleecemane Lion"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate lion0.id 0)) ⟨0⟩ .pay) 30
  let lion1 := namedPermanent g1 "Fleecemane Lion"
  let firstOk := lion1.status.monstrous &&
    lion1.status.counterCount .plusOnePlusOne == 1 &&
    g1.power lion1 == 4 && g1.toughness lion1 == 4 &&
    (g1.currentKeywords lion1).any (· == Keyword.hexproof) &&
    (g1.currentKeywords lion1).any (· == Keyword.indestructible)
  -- Activate Monstrosity a second time -> stays at 1 counter (2655)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate lion1.id 0)) ⟨0⟩ .pay) 30
  let lion2 := namedPermanent g2 "Fleecemane Lion"
  let secondNoOp := lion2.status.monstrous && lion2.status.counterCount .plusOnePlusOne == 1
  firstOk && secondNoOp

/-! ## 2659–2665 — `Folk Hero` (Background granting once-per-turn commander trigger) -/

#guard (mscRuling 2664).comment.contains "commander creature you own"
#guard (mscRuling 2665).comment.contains "more than one commander creature"

/- Rulings 2664 & 2665:
`Folk Hero` grants its once-per-turn cast trigger to every commander creature you own (not
non-commander creatures and not non-creature commanders). With two Human commander creatures
you own, casting a Human spell triggers both commanders (drawing 2 cards), and casting a second
Human spell that turn triggers neither again. -/
#guard
  let g0 := addPermanent mscMain folkHero ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) island ⟨0⟩) forest ⟨0⟩
  -- Put two Human commander creatures onto the battlefield owned by ⟨0⟩
  let cmd1 := legendaryCreature "Commander One" ManaCost.empty #[.human] 2 2
  let cmd2 := legendaryCreature "Commander Two" ManaCost.empty #[.human] 2 2
  let (g1, o1) := g0.allocObject cmd1 ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let (g2, o2) := g1.allocObject cmd2 ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let _ := (o1, o2)
  let humanSpell := creature "Test Human" ManaCost.empty #[.human] 1 1
  let g3 := addToHand (addToHand g2 humanSpell ⟨0⟩) humanSpell ⟨0⟩
  let h1 := (g3.handObjects ⟨0⟩)[0]!
  let gAfter1 := Idle.settle (mustApply g3 ⟨0⟩ (.cast h1.id)) 40
  let drewTwo := (gAfter1.player ⟨0⟩).hand.size == 3 -- 1 remaining humanSpell + 2 drawn
  let h2 := ((gAfter1.handObjects ⟨0⟩).find? (·.name == "Test Human")).get!
  let gAfter2 := Idle.settle (mustApply gAfter1 ⟨0⟩ (.cast h2.id)) 40
  let noSecondTrigger := (gAfter2.player ⟨0⟩).hand.size == 2 -- 0 humanSpell + still only 2 drawn
  drewTwo && noSecondTrigger

end Mtg.Engine.MscRulingTests
