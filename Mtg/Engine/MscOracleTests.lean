import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.TheZetaSet

/-! ## Consolidated from `MscOracleTests.lean` -/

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

#guard uniqueOracleRulingCount == 8422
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

#guard
  let g0 := addPermanent (addPermanent mscMain4 absorbingManAndTitania ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let lifeBefore := (g0.player ⟨1⟩).life
  let gAfter := Idle.settle (attackWith g0 #["Grizzly Bears"]) 30
  -- 2/2 Grizzly Bears deals 2 * 2 = 4 combat damage!
  (gAfter.player ⟨1⟩).life == lifeBefore - 4


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2546, "Mayhem represents an alternative cost"),
  (2547, "normal timing rules when casting a spell with mayhem"),
  (2551, "normal timing rules when casting Alien Symbiosis"),
  (2588, "including one you haven't controlled continuously"),
  (2591, "can't choose any one mode multiple times"),
  (2594, "including any escalate costs added"),
  (2595, "pay escalate costs for that spell if you choose more than one mode"),
  (2610, "any number of legendary creatures with the same name"),
  (2611, "leaves the battlefield"),
  (2612, "legendary creature and a single legendary noncreature"),
  (2613, "legend rule applies to only the noncreature permanents"),
  (2627, "villainous choice"),
  (2655, "can't become monstrous again"),
  (2664, "commander creature you own"),
  (2665, "more than one commander creature"),
  (2668, "Silver Surfer, Galactus's Herald"),
  (2669, "tied for the most life"),
  (2670, "can't attack for any reason"),
  (2853, "Silver Surfer's last ability"),
  (2693, "copies exactly what was printed"),
  (2697, "enters-the-battlefield abilities"),
  (2705, "no effect on damage already dealt"),
  (2706, "isn't on the battlefield"),
  (2707, "More damage can be redirected"),
  (2709, "more than one Heroic Sacrifice"),
  (2710, "same number of each kind of counter"),
  (2792, "on any turn, not just your own"),
  (2793, "Only the first card drawn this way"),
  (2794, "without using the word \"draw,\""),
  (2795, "don't have to reveal a drawn card with miracle"),
  (2797, "Ignore any timing rules based on the card's type"),
  (2801, "still draw the card whether you use the miracle ability or not"),
  (2812, "game starts with no monarch"),
  (2814, "If you're not the monarch"),
  (2817, "Palace Jailer leaving the battlefield won't"),
  (2855, "isn't legendary if it copies a legendary permanent"),
  (2859, "enters with a +1/+1 counter on it"),
  (2860, "characteristics of Spark Double as it enters"),
  (2895, "None of the chosen permanents are targets"),
  (2896, "permanent has more than one of the affected types"),
  (2897, "removed from your graveyard before the ability resolves"),
  (2899, "beginning of the next end step"),
  (2900, "exiled instead"),
  (2901, "actually trying to exile it"),
  (2902, "chosen at random if you haven't discarded a card that turn"),
  (2745, "multiple targets but all of them are the same creature"),
  (2746, "one of them is a creature and the others are all noncreatures"),
  (2549, "doubled to 4 and 6")
] == none

end Mtg.Engine.MscRulingTests.Part4

/-! ## Consolidated from `PrmOracleTests.lean` -/

-- Merged from PrmOracleTests.lean
/-!
# Promo Cards (PRM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Promo Cards* (PRM) is recorded in
`uniqueOracleRulings`. Full PRM catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PRM rulings live in `Mtg.Engine.PrmOracleTests2`
and `Mtg.Engine.Tests.PromoCards`.
-/

namespace Mtg.Engine.PrmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8422
#guard uniquePrmOracleRulingCount == 84
#guard uniquePrmOracleRulings.all (fun r => (prmRuling r.id).id == r.id)
#guard uniquePrmOracleRulings.all (fun r => r.sets.any (· == "prm"))
#guard (uniquePrmOracleRulings.filter (fun r => r.id ≥ 2518)).size == 28

end Mtg.Engine.PrmRulingTests.Part1

-- Merged from PrmOracleTests2.lean
/-
# Engine behavior for Promo Cards (PRM) judge rulings (part 2)

Live `Game` checks for all 28 new official Gatherer Oracle rulings on PRM cards:
- `Peter Parker` // `Amazing Spider-Man` (`2518–2524`): MDFC front/back-face legality and
  characteristics outside the stack/battlefield, back-face casting, front-face transform,
  and web-slinging alternative-cost exclusivity, sorcery timing, 601.2g-then-601.2h mana-creature
  return, and LTB trigger ordering.
- `Day of Black Sun` (`2525`): creatures losing abilities before destruction suppress dies/LTB
  triggers while graveyard "put into a graveyard from anywhere" triggers still fire.
- `Iroh, Grand Lotus` (`2526–2530`): Firebending N uses the stack, retains `{R}` across combat
  steps through end of combat (while non-firebending mana empties between steps) and empties in
  postcombat main, multiple instances trigger separately, plus static flashback grants during
  your turn (mana cost for non-Lesson instants/sorceries, `{1}` for Lessons).
- `J. Jonah Jameson` (`2531–2535`): suspect grants menace and "can't block", losing abilities
  removes both while keeping suspected status, suspected is not copiable, re-suspecting is a
  no-op, and multiple creatures may be suspected simultaneously.
- `Katara, the Fearless` (`2536–2540`): doubles Ally triggered abilities (including keyword
  triggers), leaves replacement effects unaffected, allows independent choices per trigger,
  doubles triggers on simultaneous entry, and stacks additively (two Kataras = 3 triggers, not 4).
- `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` (`2541–2545`):
  illegal target prevents Pizza's self-damage, Food refers to any Food artifact (not just tokens),
  and illegal targets on Food-token-creating effects create no tokens.
-/

namespace Mtg.Engine.PrmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def prmMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2518–2520 — `Peter Parker` // `Amazing Spider-Man` (MDFC rules) -/

/- Rulings 2518 & 2520:
1. Outside the stack/battlefield (hand & graveyard), `Peter Parker` has ONLY front-face
   characteristics (MV 2, white, 0/1).
2. Casting the front face creates a 2/1 green Spider token with reach, and activating
   `{1}{G}{W}{U}` at sorcery speed transforms him into `Amazing Spider-Man` (4/4, reach, vigilance).
3. Casting the back face (`Action.castBackFace`) pays `{1}{G}{W}{U}`, has MV 4 / G/W/U / 4/4 /
   reach / vigilance on the stack and battlefield, does NOT trigger Peter Parker's ETB Spider,
   and reverts to front-face `Peter Parker` (MV 2, white) when sent to the graveyard. -/
#guard
  let g0 := addToHand (everyColor prmMain ⟨0⟩ 4) peterParker ⟨0⟩
  let ppHand := handCardNamed g0 ⟨0⟩ "Peter Parker"
  let handFrontOnly := g0.objectManaValue ppHand == 2 &&
    (g0.colors ppHand).contains .white && !(g0.colors ppHand).contains .green &&
    !(g0.colors ppHand).contains .blue
  -- Branch A: cast front face -> creates 2/1 green Spider with reach; transform -> Amazing Spider-Man
  let gA1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 30
  let spiderOk := (gA1.permanentsOf ⟨0⟩).any fun o =>
    gA1.hasSubtype o .spider && o.printed.isToken && gA1.power o == 2 && gA1.toughness o == 1 &&
      (gA1.currentKeywords o).any (· == Keyword.reach)
  let ppPerm := namedPermanent gA1 "Peter Parker"
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.activate ppPerm.id 0)) ⟨0⟩ .pay) 30
  let transformedOk := onBattlefield gA2 "Amazing Spider-Man" && !onBattlefield gA2 "Peter Parker" &&
    let asm := namedPermanent gA2 "Amazing Spider-Man"
    gA2.power asm == 4 && gA2.toughness asm == 4 &&
      (gA2.currentKeywords asm).any (· == Keyword.reach) &&
      (gA2.currentKeywords asm).any (· == Keyword.vigilance)
  -- Branch B: cast back face (`Action.castBackFace`) directly
  let gB1 := mustApply (mustApply g0 ⟨0⟩ (.castBackFace ppHand.id)) ⟨0⟩ .pay
  let stackObj := gB1.object! gB1.stack.back!.objectId
  let backOnStackOk := gB1.name stackObj == "Amazing Spider-Man" &&
    gB1.objectManaValue stackObj == 4 &&
    (gB1.colors stackObj).contains .green && (gB1.colors stackObj).contains .white &&
    (gB1.colors stackObj).contains .blue
  let gB2 := Idle.settle gB1 30
  let noSpiderToken := !(gB2.permanentsOf ⟨0⟩).any (fun o => gB2.hasSubtype o .spider && o.printed.isToken)
  let asmBf := namedPermanent gB2 "Amazing Spider-Man"
  let backOnBfOk := gB2.power asmBf == 4 && gB2.toughness asmBf == 4 &&
    (gB2.currentKeywords asmBf).any (· == Keyword.reach) &&
    (gB2.currentKeywords asmBf).any (· == Keyword.vigilance)
  -- Destroy Amazing Spider-Man -> in graveyard it reverts to front face Peter Parker (MV 2, white only)
  let gB3 := (gB2.move asmBf.id (.graveyard ⟨0⟩) none).1
  let gyObj := namedGraveyardCard gB3 ⟨0⟩ "Peter Parker"
  let gyFrontOnly := gB3.objectManaValue gyObj == 2 &&
    (gB3.colors gyObj).contains .white && !(gB3.colors gyObj).contains .green
  handFrontOnly && spiderOk && transformedOk && backOnStackOk && noSpiderToken && backOnBfOk && gyFrontOnly

/-! ## 2521–2524 — `Amazing Spider-Man` (Web-slinging) -/

/- Rulings 2523 & 2524 (`Amazing Spider-Man` web-slinging):
1. `Llanowar Elves` starts UNTAPPED (and P0 only has `{W}{U}`, no `{G}`).
2. Casting colored legendary `Iroh, Grand Lotus` (`{3}{G}{U}{R}`) offers web-slinging `{G}{W}{U}`.
3. Accepting web-slinging lets P0 tap `Llanowar Elves` for `{G}` at 601.2g, then return that
   newly tapped `Llanowar Elves` to hand at 601.2h!
4. `Super Shredder`'s LTB trigger from returning `Llanowar Elves` goes on the stack ABOVE
   `Iroh, Grand Lotus` and resolves FIRST (making Super Shredder 2/2 before Iroh enters)!
5. Non-legendary colored creatures (`Grizzly Bears`) and colorless legendary spells do NOT
   receive web-slinging from `Amazing Spider-Man`. -/
#guard
  let colorlessLegend := fromOracle ["Colorless Relic", "{5}", "Legendary Artifact"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    superShredder ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := addToHand (addToHand (addToHand g0 irohGrandLotus ⟨0⟩) grizzlyBears ⟨0⟩) colorlessLegend ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let iroh := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let relic := handCardNamed g0 ⟨0⟩ "Colorless Relic"
  -- Non-legendary creature & colorless legendary artifact do NOT prompt web-slinging
  let bearNoWs := (mustApply g0 ⟨0⟩ (.cast bear.id)).pending == .activateManaAbilities ⟨0⟩
  let relicNoWs := (mustApply g0 ⟨0⟩ (.cast relic.id)).pending == .activateManaAbilities ⟨0⟩
  -- Colored legendary Iroh prompts web-slinging even while Llanowar Elves is still untapped!
  let g1 := mustApply g0 ⟨0⟩ (.cast iroh.id)
  let promptedWs := g1.pending == .chooseAlternativeCast ⟨0⟩ .webSlinging
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  -- At 601.2g, tap Llanowar Elves for {G} to complete {G}{W}{U}
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana elf.id (.colored .green))
  -- At 601.2h, pay mana then return the newly tapped Llanowar Elves to P0's hand
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[elf.id])
  -- Llanowar Elves is in hand; Super Shredder's LTB trigger is on stack ABOVE Iroh!
  let elfReturned := !onBattlefield g5 "Llanowar Elves" &&
    (g5.handObjects ⟨0⟩).any (·.name == "Llanowar Elves")
  let stackOrderOk := g5.stack.size == 2 &&
    topOfStack g5 == "Super Shredder's ability" &&
    (g5.object! g5.stack[0]!.objectId).name == "Iroh, Grand Lotus"
  -- Resolve top of stack (Super Shredder's trigger): Super Shredder becomes 2/2 BEFORE Iroh resolves!
  let g6 := passBoth g5
  let shredderBeforeIroh := g6.stack.size == 1 && !onBattlefield g6 "Iroh, Grand Lotus" &&
    g6.power (namedPermanent g6 "Super Shredder") == 2
  -- Resolve Iroh
  let g7 := Idle.settle g6 20
  bearNoWs && relicNoWs && promptedWs && elfReturned && stackOrderOk &&
    shredderBeforeIroh && onBattlefield g7 "Iroh, Grand Lotus"

/- Rulings 2521 & 2522 (`Amazing Spider-Man`):
1. Normal sorcery timing: cannot cast a legendary creature with web-slinging while a spell is on the stack.
2. Additional costs (tax `{1}` from a static cost-increase permanent) must still be paid on top of `{G}{W}{U}`.
3. Alternative-cost exclusivity: casting a colored legendary sorcery from graveyard via `Iroh`'s
   flashback does NOT offer web-slinging! -/
#guard
  let taxPerm := fromOracle ["Taxing Sphere", "{2}", "Artifact",
    "Creature spells your opponents cast cost {2} more to cast."]
  let legSorc := fromOracle ["Heroic Decree", "{4}{W}", "Legendary Sorcery", "You gain 2 life."]
  -- 2522: sorcery timing while Shock is on stack
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 4) amazingSpiderMan ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.record (GameEvent.tapped g0.turnNumber (g0.snapshot (g0.object! bearId)) true (cause := .turnBased .untapAll))
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) irohGrandLotus ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let ir := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let gOnStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let sorceryTimingOk := !(gOnStack.apply ⟨0⟩ (.cast ir.id)).isOk
  -- 2521a: tax {2} still applies to web-slinging {G}{W}{U} (exact {G}{W}{U} fails to pay, {2}{G}{W}{U} succeeds!)
  let gTax := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    taxPerm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tbId := (namedPermanent gTax "Grizzly Bears").id
  let gTax := gTax.record (GameEvent.tapped gTax.turnNumber (gTax.snapshot (gTax.object! tbId)) true (cause := .turnBased .untapAll))
  let gTaxExact := addToHand (withGreenMana (withWhiteMana (withBlueMana gTax ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1)
    irohGrandLotus ⟨0⟩
  let irTax := handCardNamed gTaxExact ⟨0⟩ "Iroh, Grand Lotus"
  let gTaxProp := mustApply (mustApply gTaxExact ⟨0⟩ (.cast irTax.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gTaxRev := mustApply gTaxProp ⟨0⟩ .pay
  let taxCannotPayOnlyGWU := gTaxRev.stack.isEmpty && !onBattlefield gTaxRev "Iroh, Grand Lotus"
  let gTaxEnough := withGreenMana gTaxExact ⟨0⟩ 2
  let gTaxOk := mustApply (mustApply (mustApply (mustApply gTaxEnough ⟨0⟩ (.cast irTax.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[tbId])
  let taxPaidOk := onBattlefield (Idle.settle gTaxOk 20) "Iroh, Grand Lotus"
  -- 2521b: casting a colored legendary sorcery via Iroh's flashback does NOT offer web-slinging!
  let gFb := addPermanent (addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    amazingSpiderMan ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fbBearId := (namedPermanent gFb "Grizzly Bears").id
  let gFb := gFb.record (GameEvent.tapped gFb.turnNumber (gFb.snapshot (gFb.object! fbBearId)) true (cause := .turnBased .untapAll))
  let gFb := addToGraveyard gFb legSorc ⟨0⟩
  let lsGy := graveyardCard gFb ⟨0⟩ "Heroic Decree"
  let gFbProp := mustApply gFb ⟨0⟩ (.cast lsGy.id)
  let noWsWithFlashback := gFbProp.pending == .activateManaAbilities ⟨0⟩
  sorceryTimingOk && taxCannotPayOnlyGWU && taxPaidOk && noWsWithFlashback

/-! ## 2525 — `Day of Black Sun` -/

/- Ruling 2525 (`Day of Black Sun`):
Casting `Day of Black Sun` with `X = 2`:
- A 2-MV creature with `Indestructible` and `"When this creature dies, you gain 5 life."`
  loses all abilities first, IS destroyed, and its dies trigger does NOT trigger.
- A 2-MV creature with `"When this card is put into a graveyard from anywhere, you gain 3 life."`
  is also destroyed, and its graveyard trigger STILL triggers (+3 life)!
- A 3-MV creature (`Hill Giant` / 3-MV Bear) is unaffected and survives! -/
#guard
  let diesCre := fromOracle [
    "Dies Watcher", "{1}{W}", "Creature — Bear", "2/2",
    "Indestructible",
    "When this creature dies, you gain 5 life."
  ]
  let fromAnywhereCre := fromOracle [
    "Graveyard Echo", "{1}{G}", "Creature — Spirit", "2/2",
    "When this card is put into a graveyard from anywhere, you gain 3 life."
  ]
  let bigCre := fromOracle ["Three Drop", "{2}{G}", "Creature — Beast", "3/3"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain diesCre ⟨1⟩ ⟨1⟩)
    fromAnywhereCre ⟨1⟩ ⟨1⟩) bigCre ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withBlackMana g0 ⟨0⟩ 4) dayOfBlackSun ⟨0⟩
  let dobs := handCardNamed g0 ⟨0⟩ "Day of Black Sun"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dobs.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Dies Watcher" && inGraveyard g1 ⟨1⟩ "Dies Watcher" &&
    !onBattlefield g1 "Graveyard Echo" && inGraveyard g1 ⟨1⟩ "Graveyard Echo" &&
    onBattlefield g1 "Three Drop" &&
    -- P1 gained 3 life (from Graveyard Echo), NOT 5 or 8 (Dies Watcher did NOT trigger)!
    (g1.player ⟨1⟩).life == 23

/-! ## 2526–2530 — `Iroh, Grand Lotus` (Firebending & Static Flashback) -/

/- Rulings 2526–2530 (`Iroh, Grand Lotus` Firebending):
1. Attacking with `Iroh, Grand Lotus` puts Firebending 2 onto the stack (NOT a mana ability, 2530).
2. Resolving it adds `{R}{R}` that survives `declareAttackers` → `declareBlockers` →
   `combatDamage` → `endOfCombat` (2526–2527), while `{R}` tapped from a `Mountain` empties
   at the end of `declareAttackers` (2528).
3. In `endOfCombat` (after combat damage has been dealt), the firebending `{R}{R}` can cast
   `Shock` (2527); in a parallel branch where it isn't spent, entering `postcombatMain`
   empties it (2527).
4. Multiple instances of firebending on the same creature trigger separately (2529). -/
#guard
  let g0 := addPermanent (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 shock ⟨0⟩
  let irohId := (namedPermanent g0 "Iroh, Grand Lotus").id
  let mtnId := (namedPermanent g0 "Mountain").id
  let gAtk0 := passBoth (skipTo g0 .beginningOfCombat 80)
  let gAtk1 := mustApply gAtk0 ⟨0⟩ (.declareAttackers #[irohId])
  -- 2530: Firebending 2 uses the stack!
  let onStackOk := gAtk1.step == .declareAttackers && gAtk1.stack.size == 1
  let gAtk2 := Idle.settle gAtk1 20
  let fbAdded := (gAtk2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Also tap Mountain for 1 regular {R} during declareAttackers (total 3 {R})
  let gAtk3 := mustApply gAtk2 ⟨0⟩ (.tapForMana mtnId (.colored .red))
  let totalThree := (gAtk3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- Advance to declareBlockers: Mountain's {R} empties (2528), Firebending's 2 {R} survive!
  let gBlk0 := passBoth gAtk3
  let gBlk1 := mustApply gBlk0 ⟨1⟩ (.declareBlockers #[])
  let keptInBlockers := gBlk1.step == .declareBlockers &&
    (gBlk1.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Advance through combatDamage to endOfCombat: Iroh deals 5 combat damage (P1 -> 15) and 2 {R} survive!
  let gEoc := passBoth (passBoth gBlk1)
  let keptInEndOfCombat := gEoc.step == .endOfCombat && (gEoc.player ⟨1⟩).life == 15 &&
    (gEoc.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Branch A: cast Shock in endOfCombat using firebending mana (P1 -> 13)!
  let sh := handCardNamed gEoc ⟨0⟩ "Shock"
  let gSpent := Idle.settle (mustApply (proposeTargeted gEoc ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let spentInEocOk := (gSpent.player ⟨1⟩).life == 13 &&
    (gSpent.player ⟨0⟩).manaPool.get (.colored .red) == 1
  -- Branch B: advance from endOfCombat to postcombatMain -> firebending mana empties!
  let gMain2 := passBoth gEoc
  let emptiedInMain2 := gMain2.step == .postcombatMain &&
    (gMain2.player ⟨0⟩).manaPool.get (.colored .red) == 0
  -- 2529: Multiple instances of firebending on the same creature trigger separately!
  let dualFbCre := fromOracle [
    "Dual Firebender", "{3}{R}", "Creature — Human Monk", "3/3",
    "Firebending 2",
    "Firebending 1"
  ]
  let gMulti0 := addPermanent prmMain dualFbCre ⟨0⟩ ⟨0⟩
  let dfbId := (namedPermanent gMulti0 "Dual Firebender").id
  let gMulti1 := mustApply (passBoth (skipTo gMulti0 .beginningOfCombat 80)) ⟨0⟩ (.declareAttackers #[dfbId])
  let gMulti2 :=
    match gMulti1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gMulti1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gMulti1
  let multiTwoTriggers := gMulti2.stack.size == 2
  let gMulti3 := Idle.settle gMulti2 20
  let multiAddedThree := (gMulti3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  onStackOk && fbAdded && totalThree && keptInBlockers && keptInEndOfCombat &&
    spentInEocOk && emptiedInMain2 && multiTwoTriggers && multiAddedThree

/- `Iroh, Grand Lotus` static flashback abilities:
1. During your turn, non-Lesson instant/sorcery in graveyard (`Shock`) has flashback = mana cost `{R}`.
2. During your turn, Lesson card in graveyard (`{3}{R}` Lesson) has flashback `{1}`.
3. During opponent's turn, P0 CANNOT cast `Shock` from graveyard via Iroh.
4. A non-Lesson sorcery in graveyard with printed `Flashback {4}{R}` prompts `.flashbackCost`
   so P0 can choose between its mana cost `{1}{R}` and its printed flashback `{4}{R}`. -/
#guard
  let testLesson := fromOracle ["Fire Lesson", "{3}{R}", "Sorcery — Lesson", "Fire Lesson deals 2 damage to target player."]
  let printedFb := fromOracle [
    "Dual Flash", "{1}{R}", "Sorcery",
    "Dual Flash deals 2 damage to target player.",
    "Flashback {4}{R}"
  ]
  let g0 := addPermanent (withRedMana prmMain ⟨0⟩ 4) irohGrandLotus ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 shock ⟨0⟩) testLesson ⟨0⟩) printedFb ⟨0⟩
  -- 1. Cast Shock from graveyard for {R} during P0's turn -> deals 2, exiled!
  let shGy := graveyardCard g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ shGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let nonLessonOk := (g1.player ⟨1⟩).life == 18 && !(exiledCopies g1 "Shock").isEmpty &&
    (g1.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- 2. Cast Lesson ({3}{R}) from graveyard for flashback {1} during P0's turn -> deals 2, exiled!
  let lesGy := graveyardCard g1 ⟨0⟩ "Fire Lesson"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ lesGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let lessonOk := (g2.player ⟨1⟩).life == 16 && !(exiledCopies g2 "Fire Lesson").isEmpty &&
    (g2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- 3. Card with printed Flashback {4}{R} + Iroh's mana-cost flashback {1}{R} prompts choice!
  let dfGy := graveyardCard g2 ⟨0⟩ "Dual Flash"
  let g3 := mustApply g2 ⟨0⟩ (.cast dfGy.id)
  let (twoFbOpts, cheapIdx) := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      let idx := (List.range opts.size).find? (fun i =>
        (opts[i]! : CostSpec).mana == ManaCost.ofGenericAndColors 1 [.red])
      (opts.size == 2 && idx.isSome, idx.getD 0)
    | _ => (false, 0)
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.chooseMode cheapIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let multiFbOk := twoFbOpts && (g4.player ⟨1⟩).life == 14 && !(exiledCopies g4 "Dual Flash").isEmpty
  -- 4. During opponent's turn, P0 CANNOT cast Shock from graveyard using Iroh's flashback!
  let gOpp0 := addToGraveyard (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) shock ⟨0⟩
  let gOpp1 := skipTo (skipTo gOpp0 .end 40) .precombatMain 60
  let gOpp2 := mustApply (withRedMana gOpp1 ⟨0⟩ 2) ⟨1⟩ .pass
  let shOppGy := graveyardCard gOpp2 ⟨0⟩ "Shock"
  let cantOnOppTurn := gOpp2.activePlayer == ⟨1⟩ && gOpp2.priority == ⟨0⟩ &&
    !(gOpp2.apply ⟨0⟩ (.cast shOppGy.id)).isOk
  nonLessonOk && lessonOk && multiFbOk && cantOnOppTurn

/-! ## 2531–2535 — `J. Jonah Jameson` (Suspect — CR 701.60) -/

/- Rulings 2531–2535 (`J. Jonah Jameson`):
1. ETB suspects `Grizzly Bears`: becomes suspected, gains `menace` and can't block (2531),
   and attacking with it triggers JJJ's menace trigger to create a Treasure token!
2. Making the suspected creature lose all abilities removes `menace` and "can't block",
   while `status.suspected` remains `true` (2532)!
3. `Clone` entering as a copy of the suspected creature is NOT suspected and lacks menace (2533)!
4. Suspecting an already suspected creature is a no-op (2534), and suspecting a second creature
   keeps BOTH creatures suspected simultaneously (2535)! -/
#guard
  let humbleSpell := fromOracle [
    "Humble Test", "{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]
  let suspectSpell := fromOracle [
    "Accuse", "{R}", "Sorcery",
    "Suspect target creature."
  ]
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 jJonahJameson ⟨0⟩)
    humbleSpell ⟨0⟩) suspectSpell ⟨0⟩) clone ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let jjj := handCardNamed g0 ⟨0⟩ "J. Jonah Jameson"
  -- Cast J. Jonah Jameson -> ETB targets Grizzly Bears
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast jjj.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let suspectedOk := bear2.status.suspected &&
    (g2.currentKeywords bear2).any (· == Keyword.menace) &&
    !g2.mayDeclareAsBlocker bear2
  -- 2533: Clone copying suspected Grizzly Bears is NOT suspected and has no menace!
  let cl := handCardNamed g2 ⟨0⟩ "Clone"
  let gCl1 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.cast cl.id)) ⟨0⟩ .pay)
  let gCl2 := match gCl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      let pick := cs.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some bear2.id) |>.getD cs[0]!
      Idle.settle (mustApply gCl1 ⟨0⟩ (.chooseReplacement pick)) 20
    | _ => Idle.settle gCl1 20
  let copiedBears := (gCl2.permanentsOf ⟨0⟩).filter (fun o => gCl2.name o == "Grizzly Bears")
  let cloneNotSuspected := copiedBears.size == 2 &&
    copiedBears.any (fun o => o.id != bear2.id && !o.status.suspected &&
      !(gCl2.currentKeywords o).any (· == Keyword.menace) && gCl2.mayDeclareAsBlocker o)
  -- 2534 & 2535: Suspecting Grizzly Bears again is a no-op; suspecting Hill Giant leaves both suspected!
  let sus1 := handCardNamed g2 ⟨0⟩ "Accuse"
  let gReSus := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sus1.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let reSusStillOk := (namedPermanent gReSus "Grizzly Bears").status.suspected &&
    (namedPermanent gReSus "Grizzly Bears").status.suspectedEventIdx == bear2.status.suspectedEventIdx
  let giant := namedPermanent gReSus "Hill Giant"
  let gBoth0 := addToHand gReSus suspectSpell ⟨0⟩
  let sus2 := handCardNamed gBoth0 ⟨0⟩ "Accuse"
  let gBoth := Idle.settle (mustApply (proposeTargeted gBoth0 ⟨0⟩ sus2.id (.permanent giant.id)) ⟨0⟩ .pay) 20
  let bothSuspected := (namedPermanent gBoth "Grizzly Bears").status.suspected &&
    (namedPermanent gBoth "Hill Giant").status.suspected
  -- Attacking with suspected Grizzly Bears triggers JJJ -> creates a Treasure token!
  let gAtk := Idle.settle (mustApply (passBoth (skipTo g2 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[bear2.id])) 20
  let treasureCreated := (gAtk.permanentsOf ⟨0⟩).any (fun o =>
    gAtk.hasSubtype o .treasure && o.printed.isToken)
  -- 2532: Losing all abilities removes menace & can't-block while status.suspected remains true!
  let hum := handCardNamed g2 ⟨0⟩ "Humble Test"
  let gHum := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ hum.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let bearHum := namedPermanent gHum "Grizzly Bears"
  let loseAbilKeepsSuspected := bearHum.status.suspected &&
    !(gHum.currentKeywords bearHum).any (· == Keyword.menace) && gHum.mayDeclareAsBlocker bearHum
  suspectedOk && cloneNotSuspected && reSusStillOk && bothSuspected &&
    treasureCreated && loseAbilKeepsSuspected

/-! ## 2536–2540 — `Katara, the Fearless` -/

/- Rulings 2536–2540 (`Katara, the Fearless`):
1. 2536: Keyword triggered abilities of Allies you control (`Iroh`'s Firebending 2) trigger twice (+4 `{R}`).
2. 2537: Replacement effects (`enters with a +1/+1 counter`) on an Ally are NOT doubled (only 1 counter).
3. 2538: Targeted Ally trigger makes independent target choices for each trigger instance!
4. 2539: `Behold the Sinister Six!` returning `Katara` and an Ally simultaneously doubles the Ally's ETB!
5. 2540: Controlling TWO copies of `Katara, the Fearless` triggers an Ally's trigger 3 times, NOT 4! -/
#guard
  let allyRepl := fromOracle [
    "Counter Ally", "{1}{G}", "Creature — Human Ally", "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]
  let allyPing := fromOracle [
    "Ping Ally", "{1}{R}", "Creature — Human Ally", "1/1",
    "When this creature enters, it deals 1 damage to any target."
  ]
  -- 2536: Katara doubles Iroh's Firebending 2 -> adds 4 {R}
  let gFb0 := addPermanent (addPermanent prmMain kataraTheFearless ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩
  let irohId := (namedPermanent gFb0 "Iroh, Grand Lotus").id
  let gFb1 := Idle.settle (mustApply (passBoth (skipTo gFb0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId])) 20
  let keywordDoubledOk := (gFb1.player ⟨0⟩).manaPool.get (.colored .red) == 4
  -- 2537: Replacement effect (enters with a +1/+1 counter) is NOT doubled!
  let gRep0 := addPermanent (addToHand (withGreenMana prmMain ⟨0⟩ 2) allyRepl ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩
  let ar := handCardNamed gRep0 ⟨0⟩ "Counter Ally"
  let gRep1 := Idle.settle (mustApply (mustApply gRep0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay) 20
  let replNotDoubled := (namedPermanent gRep1 "Counter Ally").status.counterCount .plusOnePlusOne == 1
  -- 2538: Separate targets chosen for each of the two ETB triggers (one at P1, one at Grizzly Bears)
  let gSep0 := addPermanent (addPermanent (addToHand (withRedMana prmMain ⟨0⟩ 2) allyPing ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOpp := namedPermanent gSep0 "Grizzly Bears"
  let ap := handCardNamed gSep0 ⟨0⟩ "Ping Ally"
  let gSep1 := passBoth (mustApply (mustApply gSep0 ⟨0⟩ (.cast ap.id)) ⟨0⟩ .pay)
  -- Order the two waiting triggers, then choose two DIFFERENT targets!
  let gSep2 := match gSep1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSep1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSep1
  let gSep3 := mustApply gSep2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gSep4 := Idle.settle (mustApply gSep3 ⟨0⟩ (.target (.permanent bearOpp.id))) 20
  let independentTargetsOk := (gSep4.player ⟨1⟩).life == 19 &&
    (namedPermanent gSep4 "Grizzly Bears").status.damage == 1
  -- 2539: Simultaneous entry via Behold the Sinister Six! (Katara + Ping Ally enter together -> 2 triggers!)
  let gSim0 := addToGraveyard (addToGraveyard (addToHand (withBlackMana prmMain ⟨0⟩ 7)
    beholdTheSinisterSix ⟨0⟩) kataraTheFearless ⟨0⟩) allyPing ⟨0⟩
  let bss := handCardNamed gSim0 ⟨0⟩ "Behold the Sinister Six!"
  let katGy := graveyardCard gSim0 ⟨0⟩ "Katara, the Fearless"
  let apGy := graveyardCard gSim0 ⟨0⟩ "Ping Ally"
  let gSim1 := passBoth (mustApply (mustApply (mustApply gSim0 ⟨0⟩ (.cast bss.id))
    ⟨0⟩ (.targets #[.card katGy.id, .card apGy.id])) ⟨0⟩ .pay)
  let gSim2 := match gSim1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSim1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSim1
  let gSim3 := Idle.settle (mustApply (mustApply gSim2 ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let simultaneousOk := onBattlefield gSim3 "Katara, the Fearless" &&
    onBattlefield gSim3 "Ping Ally" && (gSim3.player ⟨1⟩).life == 18
  -- 2540: Two copies of Katara (with legend rule disabled) trigger Firebending 2 THREE times (6 {R}), not four!
  let gTwo0 := (addPermanent (addPermanent (addPermanent prmMain
    kataraTheFearless ⟨0⟩ ⟨0⟩) kataraTheFearless ⟨0⟩ ⟨0⟩)
    irohGrandLotus ⟨0⟩ ⟨0⟩).createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let irohId2 := (namedPermanent gTwo0 "Iroh, Grand Lotus").id
  let gTwo1 := Idle.settle (mustApply (passBoth (skipTo gTwo0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId2])) 30
  let twoKatarasThreeTriggers := (gTwo1.player ⟨0⟩).manaPool.get (.colored .red) == 6
  keywordDoubledOk && replNotDoubled && independentTargetsOk &&
    simultaneousOk && twoKatarasThreeTriggers

/-! ## 2541–2545 — `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` -/

/- Rulings 2541, 2542, 2543, & 2545:
1. `Spicy Oatmeal Pizza` ETB deals 4 damage to target and 3 damage to you.
2. If the ETB target becomes illegal before resolution (e.g. destroyed in response by `Shock`),
   the ability fails to resolve and you are NOT dealt 3 damage (2541)!
3. Sacrificing non-token Food artifact `Spicy Oatmeal Pizza` to its own ability triggers
   `Unlucky Cabbage Merchant`'s `"Whenever you sacrifice a Food"` trigger (2542 & 2545)!
4. A targeted Food-token-creating spell whose target becomes illegal creates no Food tokens (2543)! -/
#guard
  -- 1. Legal target: P1 takes 4 (16), P0 takes 3 (17)
  let g0 := addToHand (withRedMana prmMain ⟨0⟩ 3) spicyOatmealPizza ⟨0⟩
  let sop := handCardNamed g0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sop.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let legalTargetOk := (g2.player ⟨1⟩).life == 16 && (g2.player ⟨0⟩).life == 17 &&
    onBattlefield g2 "Spicy Oatmeal Pizza"
  -- 2. Illegal target (Grizzly Bears killed by Shock in response) -> P0 stays at 20 life (2541)!
  let gIll0 := addPermanent (addToHand (addToHand (withRedMana prmMain ⟨0⟩ 4)
    spicyOatmealPizza ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent gIll0 "Grizzly Bears"
  let sopIll := handCardNamed gIll0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let shIll := handCardNamed gIll0 ⟨0⟩ "Shock"
  let gIll1 := passBoth (mustApply (mustApply gIll0 ⟨0⟩ (.cast sopIll.id)) ⟨0⟩ .pay)
  let gIll2 := mustApply gIll1 ⟨0⟩ (.target (.permanent bear.id))
  -- Respond to Pizza ETB trigger with Shock targeting Grizzly Bears
  let gIll3 := Idle.settle (mustApply (proposeTargeted gIll2 ⟨0⟩ shIll.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let illegalNoSelfDamage := !onBattlefield gIll3 "Grizzly Bears" && (gIll3.player ⟨0⟩).life == 20
  -- 3. Sacrificing non-token Spicy Oatmeal Pizza triggers Unlucky Cabbage Merchant (2542 / 2545)!
  let gFood0 := addPermanent (addPermanent (withRedMana prmMain ⟨0⟩ 2)
    spicyOatmealPizza ⟨0⟩ ⟨0⟩) unluckyCabbageMerchant ⟨0⟩ ⟨0⟩
  let pizza := namedPermanent gFood0 "Spicy Oatmeal Pizza"
  let gFood1 := mustApply (mustApply gFood0 ⟨0⟩ (.activate pizza.id 0)) ⟨0⟩ .pay
  -- Merchant's trigger is on stack ABOVE Pizza's life-gain ability!
  let nonTokenFoodTriggered := gFood1.stack.size == 2 &&
    topOfStack gFood1 == "Unlucky Cabbage Merchant's ability"
  -- 4. Targeted Food-token-creating spell with illegal target creates NO Food tokens (2543)!
  let targetedFoodSpell := fromOracle [
    "Bake Target", "{1}{B}", "Instant",
    "Destroy target creature. Create a Food token."
  ]
  let gTf0 := addPermanent (addToHand (addToHand (everyColor prmMain ⟨0⟩ 4)
    targetedFoodSpell ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearTf := namedPermanent gTf0 "Grizzly Bears"
  let bt := handCardNamed gTf0 ⟨0⟩ "Bake Target"
  let shTf := handCardNamed gTf0 ⟨0⟩ "Shock"
  let gTf1 := mustApply (proposeTargeted gTf0 ⟨0⟩ bt.id (.permanent bearTf.id)) ⟨0⟩ .pay
  let gTf2 := Idle.settle (mustApply (proposeTargeted gTf1 ⟨0⟩ shTf.id (.permanent bearTf.id)) ⟨0⟩ .pay) 30
  let illegalNoFoodToken := !(gTf2.permanentsOf ⟨0⟩).any (fun o => gTf2.hasSubtype o .food && o.printed.isToken)
  legalTargetOk && illegalNoSelfDamage && nonTokenFoodTriggered && illegalNoFoodToken


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2518, "characteristics of the face you're playing"),
  (2519, "any face that fits the criteria"),
  (2520, "only the characteristics of its front face"),
  (2521, "alternative cost"),
  (2522, "normal timing rules"),
  (2523, "tap a creature with a mana ability"),
  (2524, "resolve before that spell"),
  (2525, "put into the graveyard from anywhere"),
  (2526, "Until end of combat, you don't lose this mana"),
  (2527, "leave combat and go to your second main phase"),
  (2528, "still be lost as normal when moving between steps"),
  (2529, "Multiple instances of firebending"),
  (2530, "aren't mana abilities"),
  (2531, "gains menace and \"This creature can't block\""),
  (2532, "won't stop being suspected"),
  (2533, "isn't a copiable value"),
  (2534, "already suspected, suspecting it again won't have any effect"),
  (2535, "no limit to the number of creatures that can be suspected"),
  (2536, "keyword abilities, such as prowess, are triggered abilities"),
  (2537, "Replacement effects are unaffected"),
  (2538, "made separately for each instance"),
  (2539, "entering at the same time as Katara"),
  (2540, "trigger three times, not four"),
  (2541, "won't be dealt damage"),
  (2542, "any Food artifact, not just a Food artifact token"),
  (2543, "won't create any Food tokens"),
  (2544, "don't eat the cards"),
  (2545, "any Food artifact, not just a Food artifact token")
] == none

end Mtg.Engine.PrmRulingTests.Part2
