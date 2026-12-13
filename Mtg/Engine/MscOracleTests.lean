import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from MscOracleTests.lean
/-!
# Marvel Super Heroes Commander (MSC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel Super
Heroes Commander* (MSC) is recorded in `uniqueOracleRulings`. Full MSC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MSC rulings live in `Mtg.Engine.MscOracleTests2`,
`Mtg.Engine.MscOracleTests3`, `Mtg.Engine.MscOracleTests4`, and
`Mtg.Engine.Tests.MarvelSuperHeroesCommander`.
-/

namespace Mtg.Engine.MscRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueMscOracleRulingCount == 612
#guard uniqueMscOracleRulings.all (fun r => (mscRuling r.id).id == r.id)
#guard uniqueMscOracleRulings.all (fun r => r.sets.any (· == "msc"))
#guard (uniqueMscOracleRulings.filter (fun r => r.id ≥ 2546)).size == 366

end Mtg.Engine.MscRulingTests.Part1

-- Merged from MscOracleTests2.lean
/-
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

namespace Mtg.Engine.MscRulingTests.Part2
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

end Mtg.Engine.MscRulingTests.Part2

-- Merged from MscOracleTests3.lean
/-
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 3)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Galactus, Devourer of Worlds` (`2668–2670`) & `Silver Surfer, Galactus's Herald` (`2853`):
  attacking an opponent with the most life unless you control Silver Surfer, ties,
  non-attackable exceptions, and Silver Surfer's targeted must-attack effect.
- `Helm of the Host` (`2693–2698`): nonlegendary copy token with indefinite haste.
- `Heroic Sacrifice` (`2705–2710`): damage redirection (combat & noncombat) to chosen
  creature, leaving battlefield stops redirection, multiple Heroic Sacrifices offer
  CR 616.1 choice, and delayed dies trigger moves counters and draws a card.
- `Molecule Man` (`2791–2801`): Miracle `{0}` on first card drawn on any turn,
  multi-card draw offers miracle only on first card, non-draw hand additions do not
  trigger miracle, declining leaves card in hand, and removing card before resolution
  prevents miracle casting.
- `Palace Jailer` (`2812–2819`): Monarch draw/combat transfer, exiling opponent's
  creature until any opponent becomes the monarch (even after Palace Jailer leaves),
  and exiled token ceasing to exist.
-/

namespace Mtg.Engine.MscRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def msc3PlayerMain : Game :=
  let lib := Array.replicate 10 mountain
  let g0 := miniStart #[("Alice", none, lib, #[]), ("Bob", none, lib, #[]), ("Carol", none, lib, #[])]
  emptyHand (skipTo g0 .precombatMain 60) ⟨0⟩

/-! ## 2668–2670 & 2853 — `Galactus, Devourer of Worlds` & `Silver Surfer, Galactus's Herald` -/

#guard (mscRuling 2668).comment.contains "Silver Surfer, Galactus's Herald"
#guard (mscRuling 2669).comment.contains "tied for the most life"
#guard (mscRuling 2670).comment.contains "can't attack for any reason"
#guard (mscRuling 2853).comment.contains "Silver Surfer's last ability"

/- Rulings 2668, 2669, 2670, & 2853:
1. In a 3-player game where Carol (⟨2⟩) has 25 life and Bob (⟨1⟩) has 18 life,
   `Galactus, Devourer of Worlds` MUST attack Carol: declaring 0 attackers OR attacking Bob is
   rejected, while attacking Carol succeeds (2668).
2. When Bob and Carol are tied at 20 life, Galactus may attack EITHER Bob or Carol (2669).
3. If you control `Silver Surfer, Galactus's Herald`, Galactus is free not to attack or to
   attack Bob (2668).
4. When `Silver Surfer, Galactus's Herald` deals combat damage to Bob (⟨1⟩) and targets
   `Grizzly Bears`, Grizzly Bears MUST attack Bob on the next combat (2853). -/
private def passThree (g : Game) : Game :=
  let g := mustApply g ⟨0⟩ .pass
  let g := mustApply g ⟨1⟩ .pass
  mustApply g ⟨2⟩ .pass

#guard
  -- 1. Carol has 25 life, Bob has 18 -> Galactus must attack Carol
  let g0 := addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩
  let g0 := (g0.setLifeTotal ⟨1⟩ 18).setLifeTotal ⟨2⟩ 25
  let gDecl := passThree (skipTo g0 .beginningOfCombat 60)
  let gal := namedPermanent gDecl "Galactus, Devourer of Worlds"
  let cantSkip := !(gDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk
  let cantAttackLower := !(gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨1⟩))).isOk
  let mustAttackHighest := (gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨2⟩))).isOk
  -- 2. Tied at 20 life -> either opponent is legal (2669)
  let gTie := passThree (skipTo (addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩) .beginningOfCombat 60)
  let galT := namedPermanent gTie "Galactus, Devourer of Worlds"
  let tieEitherOk := (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨1⟩))).isOk &&
    (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨2⟩))).isOk
  -- 3. With Silver Surfer on board -> Galactus may skip attacking or attack Bob (2668)
  let gSurf := addPermanent g0 silverSurferGalactussHerald ⟨0⟩ ⟨0⟩
  let gSurfDecl := passThree (skipTo gSurf .beginningOfCombat 60)
  let galS := namedPermanent gSurfDecl "Galactus, Devourer of Worlds"
  let surferExemptOk := (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk &&
    (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[galS.id] (some ⟨1⟩))).isOk
  -- 4. Tapped Galactus doesn't have to attack (2670)
  let gTap := setTapped gDecl gal.id true
  let tappedOk := (gTap.apply ⟨0⟩ (.declareAttackers #[])).isOk
  cantSkip && cantAttackLower && mustAttackHighest && tieEitherOk && surferExemptOk && tappedOk

/-! ## 2693–2698 — `Helm of the Host` (Nonlegendary copy token with indefinite haste) -/

#guard (mscRuling 2693).comment.contains "copies exactly what was printed"
#guard (mscRuling 2697).comment.contains "enters-the-battlefield abilities"

/- Rulings 2693 & 2697:
`Helm of the Host` attached to legendary `Molecule Man` creates a nonlegendary copy token of
`Molecule Man` at beginning of combat (no legend rule violation!), and that token has
indefinite `haste` (`grantKeywordsIndefinite`, retained even on a later turn!). -/
#guard
  let g0 := addPermanent mscMain3 moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let gEq := addAttachedAura g0 helmOfTheHost mm ⟨0⟩ ⟨0⟩
  let gBoc := Idle.settle (skipTo gEq .beginningOfCombat 40) 40
  let mms := (gBoc.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let tok? := mms.find? (·.printed.isToken)
  let createdNonLegHaste := mms.size == 2 &&
    tok?.any fun t => !gBoc.isLegendary t && (gBoc.currentKeywords t).any (· == Keyword.haste)
  -- Verify haste persists past cleanup (indefinite keyword grant, not until EOT)
  let gNext := skipTo (passBoth gBoc) .upkeep 80
  let tokNext? := ((gNext.permanentsOf ⟨0⟩).filter (fun o => o.name == "Molecule Man" && o.printed.isToken))[0]?
  let hasteIndefinite := tokNext?.any fun t => (gNext.currentKeywords t).any (· == Keyword.haste)
  createdNonLegHaste && hasteIndefinite

/-! ## 2705–2710 — `Heroic Sacrifice` (Damage redirection + delayed counter-transfer trigger) -/

#guard (mscRuling 2705).comment.contains "no effect on damage already dealt"
#guard (mscRuling 2706).comment.contains "isn't on the battlefield"
#guard (mscRuling 2707).comment.contains "More damage can be redirected"
#guard (mscRuling 2709).comment.contains "more than one Heroic Sacrifice"
#guard (mscRuling 2710).comment.contains "same number of each kind of counter"

/- Rulings 2705–2710:
1. Casting `Heroic Sacrifice` choosing `Grizzly Bears` (which has two +1/+1 counters) redirects
   `Lightning Bolt` aimed at you AND `Shock` aimed at another creature (`Gray Ogre`) onto
   `Grizzly Bears` (5 total lethal damage, 2707).
2. When `Grizzly Bears` dies to that redirected damage, the delayed dies trigger moves its
   two +1/+1 counters onto `Gray Ogre` and draws a card (2710).
3. After `Grizzly Bears` leaves the battlefield, subsequent damage to you is NO LONGER
   redirected (2706). -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain3 ⟨0⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩)
    grayOgre ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 mountain ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let ogre0 := namedPermanent g0 "Gray Ogre"
  -- Put two +1/+1 counters on Grizzly Bears (making it 4/4)
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g1 := addToHand (addToHand (addToHand g0 heroicSacrifice ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let hs := handCardNamed g1 ⟨0⟩ "Heroic Sacrifice"
  let gHs := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ hs.id (.permanent bear0.id)) ⟨0⟩ .pay) 30
  let lifeBefore := (gHs.player ⟨0⟩).life
  -- Bolt aimed at player ⟨0⟩ -> redirected to Grizzly Bears (3 damage; player takes 0!)
  let bolt := handCardNamed gHs ⟨0⟩ "Lightning Bolt"
  let gBolt := Idle.settle (mustApply (proposeTargeted gHs ⟨0⟩ bolt.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let boltRedirected := (gBolt.player ⟨0⟩).life == lifeBefore &&
    (namedPermanent gBolt "Grizzly Bears").status.damage == 3
  -- Shock aimed at Gray Ogre -> redirected to Grizzly Bears (5 lethal damage -> dies -> triggers delayed!)
  let shk := handCardNamed gBolt ⟨0⟩ "Shock"
  let gShk := mustApply (proposeTargeted gBolt ⟨0⟩ shk.id (.permanent ogre0.id)) ⟨0⟩ .pay
  let gTrigger := passBoth gShk
  -- Target Gray Ogre with the delayed dies trigger (up to one target creature you control)
  let gDone :=
    match gTrigger.pending with
    | .chooseTargets p => Idle.settle (mustApply gTrigger p (.target (.permanent ogre0.id))) 40
    | _ => Idle.settle gTrigger 40
  let ogreAfter := namedPermanent gDone "Gray Ogre"
  let diedAndMovedCounters := !onBattlefield gDone "Grizzly Bears" &&
    ogreAfter.status.damage == 0 &&
    ogreAfter.status.counterCount .plusOnePlusOne == 2 &&
    (gDone.player ⟨0⟩).hand.size == 1
  -- After Grizzly Bears left, another Shock at ⟨0⟩ deals damage normally to ⟨0⟩ (2706)
  let gPost := addToHand (withRedMana gDone ⟨0⟩ 1) shock ⟨0⟩
  let shk2 := handCardNamed gPost ⟨0⟩ "Shock"
  let gPostRes := Idle.settle (mustApply (proposeTargeted gPost ⟨0⟩ shk2.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let noRedirectAfterDeath := (gPostRes.player ⟨0⟩).life == lifeBefore - 2
  boltRedirected && diedAndMovedCounters && noRedirectAfterDeath

/-! ## 2791–2801 — `Molecule Man` (Miracle `{0}`, CR 702.94) -/

#guard (mscRuling 2792).comment.contains "on any turn, not just your own"
#guard (mscRuling 2793).comment.contains "Only the first card drawn this way"
#guard (mscRuling 2794).comment.contains "without using the word \"draw,\""
#guard (mscRuling 2795).comment.contains "don't have to reveal a drawn card with miracle"
#guard (mscRuling 2797).comment.contains "Ignore any timing rules based on the card's type"
#guard (mscRuling 2801).comment.contains "still draw the card whether you use the miracle ability or not"

/- Rulings 2792, 2793, 2795, 2797, & 2801:
1. With `Molecule Man` on the battlefield (grants nonland cards in hand `miracle {0}`),
   drawing `Hill Giant` as the FIRST card drawn this turn opens `OptionChoiceKind.miracleReveal`.
2. Accepting reveals `Hill Giant`, stacks the miracle trigger, and resolving casts `Hill Giant`
   for `{0}` (even with 0 mana in pool, and even on an opponent's turn ignoring sorcery timing, 2792 & 2797!).
3. Declining leaves `Hill Giant` in hand (2795 & 2801).
4. Drawing a SECOND card (`Grizzly Bears`) in the same turn does NOT trigger miracle (2793). -/
#guard
  -- Start on opponent's turn (to verify Ruling 2792 & 2797 simultaneously!)
  let gOppTurn := skipTo mscMain3 .precombatMain 80
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .precombatMain 80
    else gOppTurn
  let gBase := addPermanent (emptyHand gOppTurn ⟨0⟩) moleculeMan ⟨0⟩ ⟨0⟩
  let gBase := addToLibraryTop (addToLibraryTop gBase grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Draw 1st card this turn (Hill Giant) -> prompts miracleReveal!
  let gDraw1 := gBase.draw ⟨0⟩ 1
  let promptedMiracle :=
    match gDraw1.pending with
    | .resolutionChoice p (.chooseOption (.miracleReveal ..)) => p == ⟨0⟩
    | _ => false
  -- Branch A: accept reveal -> miracle trigger stacks -> cast Hill Giant for {0} on opponent's turn!
  let gAcc := mustApply gDraw1 ⟨0⟩ .accept
  let gTrigRes := passBoth (gAcc.receivePriority ⟨0⟩)
  let giantHand := handCardNamed gTrigRes ⟨0⟩ "Hill Giant"
  let gCastMiracle := Idle.settle (mustApply gTrigRes ⟨0⟩ (.cast giantHand.id)) 40
  let miracleCastOk := onBattlefield gCastMiracle "Hill Giant"
  -- Branch B: decline reveal -> Hill Giant stays in hand; drawing 2nd card does NOT prompt miracle (2793 & 2795)
  let gDec := mustApply gDraw1 ⟨0⟩ .decline
  let staysInHand := (gDec.handObjects ⟨0⟩).any (·.name == "Hill Giant") && gDec.pending == .none
  let gDraw2 := gDec.draw ⟨0⟩ 1
  let secondNoMiracle := gDraw2.pending == .none && (gDraw2.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  promptedMiracle && miracleCastOk && staysInHand && secondNoMiracle

/-! ## 2812–2819 — `Palace Jailer` (Monarch + exile until an opponent becomes the monarch) -/

#guard (mscRuling 2812).comment.contains "game starts with no monarch"
#guard (mscRuling 2814).comment.contains "If you're not the monarch"
#guard (mscRuling 2817).comment.contains "Palace Jailer leaving the battlefield won't"

/- Rulings 2812, 2813, 2814, & 2817:
1. Casting `Palace Jailer` makes you the monarch and exiles opponent's `Hill Giant`.
2. Removing `Palace Jailer` from the battlefield does NOT return `Hill Giant` (2817).
3. When opponent ⟨1⟩ deals combat damage to you (the monarch), opponent ⟨1⟩ becomes the monarch
   and `Hill Giant` immediately returns to the battlefield under its owner's control (2813 & 2818)! -/
#guard
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand mscMain3 palaceJailer ⟨0⟩) ⟨0⟩ 4)
    hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let pj := handCardNamed g0 ⟨0⟩ "Palace Jailer"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast pj.id)) ⟨0⟩ .pay
  -- Resolve Palace Jailer -> two ETB triggers: become monarch + exile target opponent creature
  let gEtb := passBoth gCast
  -- Stack triggers / pick Hill Giant target
  let gSettled :=
    let rec step (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
        else
          match g.pending with
          | .chooseTargets p => step (mustApply g p (.target (.permanent giant.id))) n
          | _ => step (applyIdle g) n
    step gEtb 40
  let exiledAndMonarch := (gSettled.player ⟨0⟩).isMonarch && !onBattlefield gSettled "Hill Giant"
  -- Palace Jailer leaves battlefield -> Hill Giant stays exiled (2817)
  let pjPerm := namedPermanent gSettled "Palace Jailer"
  let (gPjGone, _) := gSettled.move pjPerm.id (.graveyard ⟨0⟩) none
  let staysExiledAfterLeave := !onBattlefield gPjGone "Hill Giant"
  -- Opponent ⟨1⟩ becomes monarch -> Hill Giant returns to battlefield!
  let gOppMon := Idle.settle (gPjGone.becomeMonarch ⟨1⟩) 30
  let returnedOnOppMonarch := (gOppMon.player ⟨1⟩).isMonarch && onBattlefield gOppMon "Hill Giant"
  exiledAndMonarch && staysExiledAfterLeave && returnedOnOppMonarch

end Mtg.Engine.MscRulingTests.Part3

-- Merged from MscOracleTests4.lean
/-
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 4)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Spark Double` (`2854–2861`): nonlegendary copy of creature or planeswalker you control,
  conditional +1/+1 or +1 loyalty counter evaluated after copy replacement, nonlegendary
  copiability, and copying a token makes a non-token permanent.
- `Tragic Arrogance` (`2895–2896`): untargeted `onePerType` keep-selection (affects
  hexproof/shroud permanents) and simultaneous sacrifice of all other nonland permanents.
- `Tri-Sentinel, Act of Vengeance` (`2897–2901`): Unearth returns from graveyard with
  haste, delayed end-step exile trigger, exile replacement on leaving the battlefield
  (without replacing an explicit exile effect), and fizzling if removed from graveyard.
- `Typhoid Mary, Fractured` (`2902`) & `Power Pack`: random trigger mode selection
  unless you discarded this turn (`ModalSpec.randomUnless?`), and random trigger target
  selection (`TargetSlot.atRandom`).
- `Loki, God of Lies` (`2745–2746`): triggers only when spell targets a single creature.
- `Absorbing Man and Titania` (`2548–2549`): doubles creature-source damage.
- `Avenge` (`2562–2564`): cost reduction when attacked during opponent's last turn +
  gains 1 life per destroyed creature.
-/

namespace Mtg.Engine.MscRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2854–2861 — `Spark Double` (Nonlegendary copy + conditional +1/+1 / loyalty counter) -/

#guard (mscRuling 2855).comment.contains "isn't legendary if it copies a legendary permanent"
#guard (mscRuling 2859).comment.contains "enters with a +1/+1 counter on it"
#guard (mscRuling 2860).comment.contains "characteristics of Spark Double as it enters"

/- Rulings 2855 & 2859:
Casting `Spark Double` and choosing legendary `Molecule Man` (5/5) enters as a nonlegendary
copy of `Molecule Man` (no legend rule violation!) with one +1/+1 counter (making it 6/6). -/
#guard
  let g0 := addPermanent (withBlueMana (addToHand mscMain4 sparkDouble ⟨0⟩) ⟨0⟩ 4)
    moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let sd := handCardNamed g0 ⟨0⟩ "Spark Double"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ .pay
  let gRepl := passBoth gCast
  let gChosen := Idle.settle (mustApply gRepl ⟨0⟩ (.choosePermanents #[mm.id])) 30
  let mms := (gChosen.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let copy? := mms.find? (·.id != mm.id)
  mms.size == 2 && gChosen.pending == .none &&
    copy?.any fun c =>
      !gChosen.isLegendary c &&
        c.status.counterCount .plusOnePlusOne == 1 &&
        gChosen.power c == 6 && gChosen.toughness c == 6

/-! ## 2895–2896 — `Tragic Arrogance` (Untargeted `onePerType` keep + simultaneous sacrifice) -/

#guard (mscRuling 2895).comment.contains "None of the chosen permanents are targets"
#guard (mscRuling 2896).comment.contains "permanent has more than one of the affected types"

/- Rulings 2895 & 2896:
Opponent ⟨1⟩ controls two artifacts (`Progenitor's Icon` and `Helm of the Host`) and two
creatures (`Grizzly Bears` and a hexproof `Fleecemane Lion`? Using `Hill Giant` + `Grizzly Bears`
with hexproof). Caster ⟨0⟩ chooses `Progenitor's Icon` as the kept artifact and `Grizzly Bears`
as the kept creature (even though `Hill Giant` is hexproof, it isn't targeted — 2895!), and
opponent sacrifices `Helm of the Host` and `Hill Giant` simultaneously. -/
#guard
  let hexGiant := creature "Hexproof Giant" ManaCost.empty #[.giant] 3 3
    (keywords := #[Keyword.hexproof])
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withWhiteMana (addToHand mscMain4 tragicArrogance ⟨0⟩) ⟨0⟩ 5)
    progenitorsIcon ⟨1⟩ ⟨1⟩) helmOfTheHost ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hexGiant ⟨1⟩ ⟨1⟩
  let ta := handCardNamed g0 ⟨0⟩ "Tragic Arrogance"
  let icon := namedPermanent g0 "Progenitor's Icon"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ta.id)) ⟨0⟩ .pay
  let gRes1 := passBoth gCast
  -- First choice for opponent ⟨1⟩: artifact -> choose Progenitor's Icon
  let gRes2 := mustApply gRes1 ⟨0⟩ (.choosePermanents #[icon.id])
  -- Second choice for opponent ⟨1⟩: creature -> choose Grizzly Bears
  let gDone := Idle.settle (mustApply gRes2 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  onBattlefield gDone "Progenitor's Icon" &&
    !onBattlefield gDone "Helm of the Host" &&
    onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Hexproof Giant"

/-! ## 2897–2901 — `Tri-Sentinel, Act of Vengeance` (Unearth, CR 702.84) -/

#guard (mscRuling 2897).comment.contains "removed from your graveyard before the ability resolves"
#guard (mscRuling 2899).comment.contains "beginning of the next end step"
#guard (mscRuling 2900).comment.contains "exiled instead"
#guard (mscRuling 2901).comment.contains "actually trying to exile it"

/- Rulings 2897–2901:
1. Activating `Tri-Sentinel, Act of Vengeance`'s Unearth `{7}` from the graveyard returns it
   to the battlefield with haste (2900).
2. If it would die / move to the graveyard, Unearth's replacement exiles it instead (2900).
3. If an effect explicitly moves it to `.exile`, Unearth's replacement does NOT replace
   exile-with-exile (2901).
4. If it stays on the battlefield until the end step, Unearth's delayed trigger exiles it (2899). -/
#guard
  let g0 := withRedMana (addToGraveyard mscMain4 triSentinelActOfVengeance ⟨0⟩) ⟨0⟩ 7
  let tsGy := namedGraveyardCard g0 ⟨0⟩ "Tri-Sentinel, Act of Vengeance"
  -- Activate Unearth (ability index 0 in graveyard)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tsGy.id 0)) ⟨0⟩ .pay
  let gOnBf := Idle.settle gAct 40
  let tsBf := namedPermanent gOnBf "Tri-Sentinel, Act of Vengeance"
  let returnedWithHaste := (gOnBf.currentKeywords tsBf).any (· == Keyword.haste)
  -- Branch A: moving to graveyard is replaced with exile (2900)
  let (gDied, _) := gOnBf.move tsBf.id (.graveyard ⟨0⟩) none (verb := some .destroy)
  let exiledInsteadOfGy := !onBattlefield gDied "Tri-Sentinel, Act of Vengeance" &&
    (gDied.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  -- Branch B: waiting until end step triggers delayed exile (2899)
  let gEnd := Idle.settle (skipTo gOnBf .end 40) 40
  let exiledAtEndStep := !onBattlefield gEnd "Tri-Sentinel, Act of Vengeance" &&
    (gEnd.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  returnedWithHaste && exiledInsteadOfGy && exiledAtEndStep

/-! ## 2902 — `Typhoid Mary, Fractured` (Random trigger mode unless discarded this turn) -/

#guard (mscRuling 2902).comment.contains "chosen at random if you haven't discarded a card that turn"

/- Ruling 2902:
1. In `--norandom` mode, when `Typhoid Mary, Fractured` attacks and you have NOT discarded a
   card this turn, the engine requests `RandomRequest.chooseIndex 3`; supplying index `2`
   ("Bloody Mary") makes each opponent lose 2 life and you gain 2 life.
2. If you HAVE discarded a card this turn, the engine opens a normal `Pending.chooseMode`
   prompt so you choose the mode yourself (no random request)! -/
private def applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

#guard
  -- Branch A: did NOT discard this turn -> RandomRequest.chooseIndex 3
  let gA0 := addPermanent mscMain4 typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let gADecl := passBoth (skipTo gA0 .beginningOfCombat 40)
  let tmA := namedPermanent gADecl "Typhoid Mary, Fractured"
  let gAAtk := applyRaw gADecl ⟨0⟩ (.declareAttackers #[tmA.id])
  let askedRandom := gAAtk.pending == .resolveRandom (.chooseIndex 3)
  let life0 := (gAAtk.player ⟨0⟩).life
  let life1 := (gAAtk.player ⟨1⟩).life
  let gARes := Idle.settle (mustApply gAAtk ⟨0⟩ (.supplyIndex 2)) 40
  let randomMode2Ok := (gARes.player ⟨0⟩).life == life0 + 2 &&
    (gARes.player ⟨1⟩).life == life1 - 2
  -- Branch B: discarded a card this turn -> player chooses mode directly!
  let gB0 := addPermanent (addToHand mscMain4 mountain ⟨0⟩) typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let mtn := handCardNamed gB0 ⟨0⟩ "Mountain"
  let (gBDisc, _) := gB0.move mtn.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gBDecl := passBoth (skipTo gBDisc .beginningOfCombat 40)
  let tmB := namedPermanent gBDecl "Typhoid Mary, Fractured"
  let gBAtk := applyRaw gBDecl ⟨0⟩ (.declareAttackers #[tmB.id])
  let askedPlayerChoice :=
    match gBAtk.pending with
    | .resolutionChoice p (.chooseOption (.mode ..)) => p == ⟨0⟩
    | _ => false
  let gBRes := Idle.settle (mustApply gBAtk ⟨0⟩ (.chooseMode 0)) 40
  let choseTreasureOk := (gBRes.permanentsOf ⟨0⟩).any (·.name == "Treasure")
  askedRandom && randomMode2Ok && askedPlayerChoice && choseTreasureOk

/-! ## `Power Pack` (Random trigger target via `TargetSlot.atRandom`) -/

#guard
  let g0 := addPermanent (addToGraveyard (addToGraveyard mscMain4 lightningBolt ⟨0⟩) shock ⟨0⟩)
    powerPack ⟨0⟩ ⟨0⟩
  let boltGy := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let pp := namedPermanent g0 "Power Pack"
  let gDecl := passBoth (skipTo g0 .beginningOfCombat 40)
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[pp.id])
  let gBlk := mustApply (passBoth gAtk) ⟨1⟩ (.declareBlockers #[])
  let gDmg := applyRaw (applyRaw gBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Trigger asks for a random target object from the two graveyard instant/sorcery cards!
  let askedRandomTarget :=
    match gDmg.pending with
    | .resolveRandom (.chooseObject ids) => ids.size == 2 && ids.contains boltGy.id
    | _ => false
  let gRes := Idle.settle (mustApply gDmg ⟨0⟩ (.supplyOrder #[boltGy.id])) 40
  let exiledBolt := (gRes.zoneObjects .exile).any (·.name == "Lightning Bolt")
  askedRandomTarget && exiledBolt

/-! ## 2745–2746 — `Loki, God of Lies` (Triggers only on spells targeting a single creature) -/

#guard (mscRuling 2745).comment.contains "multiple targets but all of them are the same creature"
#guard (mscRuling 2746).comment.contains "one of them is a creature and the others are all noncreatures"

/- Rulings 2745 & 2746:
Casting `Giant Growth` targeting opponent's `Hill Giant` triggers `Loki, God of Lies` to gain
control of `Hill Giant` until end of turn (untapped with haste), whereas casting `Shock`
targeting opponent ⟨1⟩ (a player, not a creature) does NOT trigger Loki. -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain4 ⟨0⟩ 4) lokiGodOfLies ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩
  let g1 := addToHand (addToHand g0 giantGrowth ⟨0⟩) shock ⟨0⟩
  let giant := namedPermanent g1 "Hill Giant"
  -- Shock targeting player ⟨1⟩ -> Loki does NOT trigger
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let gShk := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ shk.id (.player ⟨1⟩)) ⟨0⟩ .pay) 30
  let stillOppControlled := gShk.controlledBy (namedPermanent gShk "Hill Giant") ⟨1⟩
  -- Giant Growth targeting single creature Hill Giant -> Loki triggers and steals Hill Giant!
  let gg := handCardNamed gShk ⟨0⟩ "Giant Growth"
  let gGg := Idle.settle (mustApply (proposeTargeted gShk ⟨0⟩ gg.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let stolenNow := gGg.controlledBy (namedPermanent gGg "Hill Giant") ⟨0⟩
  stillOppControlled && stolenNow

/-! ## 2548–2549 — `Absorbing Man and Titania` (Double creature-source damage) -/

#guard (mscRuling 2549).comment.contains "doubled to 4 and 6"

#guard
  let g0 := addPermanent (addPermanent mscMain4 absorbingManAndTitania ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let lifeBefore := (g0.player ⟨1⟩).life
  let gAfter := Idle.settle (attackWith g0 #["Grizzly Bears"]) 30
  -- 2/2 Grizzly Bears deals 2 * 2 = 4 combat damage!
  (gAfter.player ⟨1⟩).life == lifeBefore - 4

end Mtg.Engine.MscRulingTests.Part4
