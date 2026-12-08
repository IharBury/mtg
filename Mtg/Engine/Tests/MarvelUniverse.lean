import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Marvel Universe / Source Material Cards (MAR) card & mechanic smoke tests

Live `Game` checks exercising MAR runtime features and unruled/key MAR cards:
- `Arachnogenesis`: creates X 1/2 green Spider tokens with reach where X = attacking
  creatures, and prevents all combat damage from non-Spider creatures while Spider tokens
  still deal combat damage.
- `Tangle`: prevents all combat damage this turn and keeps attacking creatures tapped
  through their controller's next untap step.
- `Fight to the Death`: destroys blocked and blocking creatures while leaving unblocked
  attackers alive.
- `Massacre Girl`: `-1 / -1` ETB + delayed death-trigger chain reaction clearing escalating
  toughnesses while Massacre Girl survives.
- `Ephemerate`: immediate exile-and-return flicker plus Rebound free cast on next upkeep.
- `Don't Move`: destroys tapped creatures and sets up an until-your-next-turn trigger
  that destroys any creature that becomes tapped (without affecting creatures entering tapped).
- `Fiery Emancipation`: triples damage dealt by sources you control.
- `Harbinger of the Seas`: turns nonbasic lands into Islands with `{T}: Add {U}`.
- `Rest in Peace`: exiles all graveyards on ETB and exiles cards/tokens instead of dying.
- `Simulacrum Synthesizer`: ETB scry 2 and MV ≥ 3 artifact ETB Construct tokens scaling
  with artifacts you control.
- `Storm, Force of Nature`: combat damage to a player grants `storm` to your next instant
  or sorcery spell cast this turn.
- `Traumatize`: mills half of target player's library, rounded down.
- `Wedding Ring`: ETB when cast gives target opponent a token copy, and opponent's
  on-turn draws/life gain trigger matching draws/life gain for you.
- `Teferi's Protection`: phases out all permanents you control, grants protection from
  everything, prevents life total changes, and exiles itself.
- `Defense of the Heart`: upkeep intervening-if trigger when an opponent controls three
  or more creatures sacrifices itself to put up to two creatures from library onto battlefield.
- `Iron Man, Titan of Innovation`: attack trigger creates a Treasure and optionally
  sacrifices a noncreature artifact to tutor an artifact with MV = 1 + sacrificed MV tapped.
-/

namespace Mtg.Engine.Tests.MarvelUniverse

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marCardMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### `Arachnogenesis` (Spider tokens + non-Spider combat damage prevention) -/

#guard
  let g0 := addPermanent (addPermanent marCardMain grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120
    else gOpp
  let g1 := passBoth gOpp
  let bear := namedPermanent g1 "Grizzly Bears"
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let g2 := mustApply g1 ⟨1⟩ (.declareAttackers #[bear.id, baloth.id])
  let g2 := withGreenMana (addToHand g2 arachnogenesis ⟨0⟩) ⟨0⟩ 3
  let g2 := mustApply g2 ⟨1⟩ .pass
  let arach := handCardNamed g2 ⟨0⟩ "Arachnogenesis"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast arach.id)) ⟨0⟩ .pay) 40
  let spiders := (g3.permanentsOf ⟨0⟩).filter (·.name == "Spider")
  let madeTwoSpiders := spiders.size == 2 &&
    spiders.all (fun s => g3.power s == 1 && g3.toughness s == 2 &&
      (g3.currentKeywords s).any (· == Keyword.reach))
  -- Block Grizzly Bears with BOTH 1/2 Spiders: Spiders deal 2 total combat damage (Bear dies!),
  -- while Bear & unblocked Baloth deal 0 combat damage (non-Spider combat damage prevented!)
  let myLife0 := (g3.player ⟨0⟩).life
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨0⟩ (.declareBlockers #[(spiders[0]!.id, bear.id), (spiders[1]!.id, bear.id)])
  let gRes := Idle.settle (passBoth g5) 40
  madeTwoSpiders &&
    (gRes.player ⟨0⟩).life == myLife0 &&
    !onBattlefield gRes "Grizzly Bears" &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Spider")).size == 2

/-! ### `Tangle` (prevent combat damage + attackers skip next untap step) -/

#guard
  let g0 := addPermanent marCardMain rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120
    else gOpp
  let g1 := passBoth gOpp
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let g2 := mustApply g1 ⟨1⟩ (.declareAttackers #[baloth.id])
  let g2 := withGreenMana (addToHand g2 tangle ⟨0⟩) ⟨0⟩ 2
  let g2 := mustApply g2 ⟨1⟩ .pass
  let tang := handCardNamed g2 ⟨0⟩ "Tangle"
  let myLife0 := (g2.player ⟨0⟩).life
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast tang.id)) ⟨0⟩ .pay) 40
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨0⟩ (.declareBlockers #[])
  let g6 := Idle.settle (passBoth g5) 40
  let noCombatDmg := (g6.player ⟨0⟩).life == myLife0
  -- Advance to opponent's NEXT turn precombat main: Baloth stayed tapped!
  let gMyNext := skipTo g6 .precombatMain 120
  let gMyNext := if gMyNext.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext) .precombatMain 120 else gMyNext
  let gOppNext := skipTo (passBoth gMyNext) .precombatMain 120
  let gOppNext := if gOppNext.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext) .precombatMain 120 else gOppNext
  noCombatDmg && (namedPermanent gOppNext "Rumbling Baloth").status.tapped

/-! ### `Fight to the Death` (destroys blocked & blocking, spares unblocked) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana (withWhiteMana (addToHand marCardMain fightToTheDeath ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let bear := namedPermanent g1 "Grizzly Bears"
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let spider := namedPermanent g1 "Giant Spider"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bear.id, baloth.id])
  let g3 := passBoth g2
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(spider.id, bear.id)])
  let g4 := withRedMana (withWhiteMana g4 ⟨0⟩ 2) ⟨0⟩ 2
  let ftd := handCardNamed g4 ⟨0⟩ "Fight to the Death"
  let gRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast ftd.id)) ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Giant Spider" &&
    onBattlefield gRes "Rumbling Baloth"

/-! ### `Massacre Girl` (chain `-1 / -1` delayed triggers) -/

#guard
  let oneOne : CardDef := creature "One One" ManaCost.empty #[] 1 1
  let threeThree : CardDef := creature "Three Three" ManaCost.empty #[] 3 3
  let g0 := addPermanent (addPermanent (addPermanent
    (withBlackMana (addToHand marCardMain massacreGirl ⟨0⟩) ⟨0⟩ 5)
    oneOne ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) threeThree ⟨1⟩ ⟨1⟩
  let mg := handCardNamed g0 ⟨0⟩ "Massacre Girl"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mg.id)) ⟨0⟩ .pay) 60
  onBattlefield gRes "Massacre Girl" &&
    !onBattlefield gRes "One One" &&
    !onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Three Three"

/-! ### `Ephemerate` (flicker + Rebound on next upkeep) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand marCardMain ephemerate ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let eph := handCardNamed g0 ⟨0⟩ "Ephemerate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ eph.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  let reboundedToExile := (exiledCopies g1 "Ephemerate").size == 1 && onBattlefield g1 "Grizzly Bears"
  -- Advance to ⟨0⟩'s next upkeep -> Rebound triggers and lets ⟨0⟩ cast Ephemerate for free!
  let gUp := skipTo (passBoth g1) .upkeep 120
  let gUp := if gUp.activePlayer == ⟨1⟩ then skipTo (passBoth gUp) .upkeep 120 else gUp
  let gUp1 := passBoth gUp
  let ephEx := (exiledCopies gUp1 "Ephemerate")[0]!
  let gUp2 := match gUp1.pending with
    | .resolutionChoice p _ => mustApply gUp1 p (.cast ephEx.id)
    | _ => gUp1
  let bear2 := namedPermanent gUp2 "Grizzly Bears"
  let gUp3 := match gUp2.pending with
    | .chooseTargets p => mustApply gUp2 p (.target (.permanent bear2.id))
    | _ => gUp2
  let gUp4 := match gUp3.pending with
    | .activateManaAbilities p => mustApply gUp3 p .pay
    | _ => gUp3
  let gRes := Idle.settle gUp4 40
  reboundedToExile &&
    (exiledCopies gRes "Ephemerate").isEmpty &&
    onBattlefield gRes "Grizzly Bears"

/-! ### `Don't Move` (destroys tapped creatures + delayed becomes-tapped destruction) -/

#guard
  let g0 := addPermanent (addPermanent
    (withWhiteMana (addToHand marCardMain dontMove ⟨0⟩) ⟨0⟩ 5)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.becomeTapped bear
  let dm := handCardNamed g0 ⟨0⟩ "Don't Move"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ .pay) 40
  let tappedDestroyedUntappedSurvived :=
    !onBattlefield g1 "Grizzly Bears" && onBattlefield g1 "Rumbling Baloth"
  -- Tapping Rumbling Baloth before ⟨0⟩'s next turn triggers destruction!
  let baloth1 := namedPermanent g1 "Rumbling Baloth"
  let g2 := Idle.settle ((g1.becomeTapped baloth1).receivePriority ⟨0⟩) 40
  tappedDestroyedUntappedSurvived && !onBattlefield g2 "Rumbling Baloth"

/-! ### `Fiery Emancipation` (triples damage from sources you control) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand marCardMain lightningBolt ⟨0⟩) ⟨0⟩ 2)
    fieryEmancipation ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  (g1.player ⟨1⟩).life == oppLife0 - 9

/-! ### `Harbinger of the Seas` (nonbasic lands become Islands) -/

#guard
  let nonbasic : CardDef :=
    { (land "Mystic Mesa" "{T}: Add {R}.") with supertypes := #[] }
  let g0 := addPermanent (addPermanent marCardMain harbingerOfTheSeas ⟨0⟩ ⟨0⟩) nonbasic ⟨1⟩ ⟨1⟩
  let mesa := namedPermanent g0 "Mystic Mesa"
  let mesaMana := ((g0.manaSources ⟨1⟩).find? (fun (o, _) => o.id == mesa.id)).map Prod.snd |>.getD #[]
  g0.hasSubtype mesa .island &&
    mesaMana.contains (.colored .blue) &&
    !mesaMana.contains (.colored .red)

/-! ### `Rest in Peace` (ETB exiles graveyards + replaces dying with exile) -/

#guard
  let g0 := addPermanent (addToGraveyard
    (withWhiteMana (withBlackMana (withRedMana
      (addToHand (addToHand marCardMain restInPeace ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2)
    forest ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let rip := handCardNamed g0 ⟨0⟩ "Rest in Peace"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay) 40
  let gyExiledOnEtb := (g1.player ⟨1⟩).graveyard.isEmpty && (exiledCopies g1 "Forest").size == 1
  let bear := namedPermanent g1 "Grizzly Bears"
  let term := handCardNamed g1 ⟨0⟩ "Terminate"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ term.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  gyExiledOnEtb && (g2.player ⟨1⟩).graveyard.isEmpty && (exiledCopies g2 "Grizzly Bears").size == 1

/-! ### `Simulacrum Synthesizer` (Construct token scales with artifacts you control) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand marCardMain hornOfGreed ⟨0⟩) ⟨0⟩ 3)
    simulacrumSynthesizer ⟨0⟩ ⟨0⟩
  let horn := handCardNamed g0 ⟨0⟩ "Horn of Greed"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast horn.id)) ⟨0⟩ .pay) 40
  -- 3 artifacts total: Simulacrum Synthesizer + Horn of Greed + Construct token -> Construct is 3/3!
  let construct := namedPermanent g1 "Construct"
  g1.power construct == 3 && g1.toughness construct == 3

/-! ### `Storm, Force of Nature` (combat damage grants storm to next instant/sorcery) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand marCardMain shock ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3)
    stormForceOfNature ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Storm, Force of Nature"]) 40
  -- Advance to postcombat main: cast Shock first (spellsCastThisTurn += 1, triggers storm = 0 copies -> 2 dmg)
  -- Wait: Storm gives storm to the NEXT instant/sorcery! Cast a creature first, THEN Shock -> 1 storm copy = 4 dmg!
  let gMain2 := skipTo gHit .postcombatMain 40
  let gMain2 := addToHand (withRedMana (withGreenMana gMain2 ⟨0⟩ 2) ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let bear := handCardNamed gMain2 ⟨0⟩ "Grizzly Bears"
  let gAfterBear := Idle.settle (mustApply (mustApply gMain2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let shk := handCardNamed gAfterBear ⟨0⟩ "Shock"
  let gAfterShock := Idle.settle (mustApply (proposeTargeted gAfterBear ⟨0⟩ shk.id (.player ⟨1⟩)) ⟨0⟩ .pay) 60
  -- Storm dealt 3 combat damage + Shock (2) + 1 storm copy (2) = 7 total damage!
  (gAfterShock.player ⟨1⟩).life == oppLife0 - 7

/-! ### `Traumatize` (mill half library rounded down) -/

#guard
  let g0 := withBlueMana (addToHand marCardMain traumatize ⟨0⟩) ⟨0⟩ 5
  let libBefore := (g0.player ⟨1⟩).library.size
  let traum := handCardNamed g0 ⟨0⟩ "Traumatize"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ traum.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  (g1.player ⟨1⟩).library.size == libBefore - (libBefore / 2)

/-! ### `Wedding Ring` (gives opponent a copy when cast, shares draws on opponent's turn) -/

#guard
  let g0 := withWhiteMana (addToHand (addToLibraryTop marCardMain mountain ⟨0⟩) weddingRing ⟨0⟩) ⟨0⟩ 4
  let wr := handCardNamed g0 ⟨0⟩ "Wedding Ring"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wr.id)) ⟨0⟩ .pay) 40
  let oppHasRing := ((g1.permanentsOf ⟨1⟩).filter (·.name == "Wedding Ring")).size == 1
  -- Move to opponent's precombat main (opponent drew during their draw step -> triggered ⟨0⟩'s draw!)
  let myHandBefore := (g1.player ⟨0⟩).hand.size
  let gOpp := skipTo (passBoth g1) .precombatMain 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120 else gOpp
  let gOpp := Idle.settle gOpp 40
  oppHasRing && (gOpp.player ⟨0⟩).hand.size == myHandBefore + 1

/-! ### `Teferi's Protection` (phases out permanents, life total can't change, exiles itself) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand marCardMain teferisProtection ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let tp := handCardNamed g0 ⟨0⟩ "Teferi's Protection"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tp.id)) ⟨0⟩ .pay) 40
  let bearPhasedOut := !onBattlefield g1 "Grizzly Bears"
  let exiledSelf := (exiledCopies g1 "Teferi's Protection").size == 1
  -- Unpreventable damage still can't change life total!
  let gDmg := g1.dealDamageToPlayer ⟨0⟩ 5 (preventable := false)
  let lifeUnchanged := (gDmg.player ⟨0⟩).life == life0
  bearPhasedOut && exiledSelf && lifeUnchanged

/-! ### `Defense of the Heart` (upkeep intervening-if ≥ 3 opponent creatures) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToLibraryTop (addToLibraryTop marCardMain grizzlyBears ⟨0⟩) rumblingBaloth ⟨0⟩)
    defenseOfTheHeart ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gUp := skipTo (passBoth g0) .upkeep 120
  let gUp := if gUp.activePlayer == ⟨1⟩ then skipTo (passBoth gUp) .upkeep 120 else gUp
  let gUp1 := passBoth gUp
  let balothLib := (gUp1.objects.find? (fun o => o.name == "Rumbling Baloth" && o.zone == .library ⟨0⟩)).get!
  let gUp2 := match gUp1.pending with
    | .resolutionChoice p _ => mustApply gUp1 p (.choosePermanents #[balothLib.id])
    | _ => gUp1
  let gRes := Idle.settle gUp2 40
  !onBattlefield gRes "Defense of the Heart" &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Rumbling Baloth")).size == 1

/-! ### `Iron Man, Titan of Innovation` (Treasure + sacrifice artifact -> tutor MV + 1 tapped) -/

#guard
  -- Attack with Iron Man -> creates Treasure (MV 0), sacrifice Treasure -> tutor MV 1 artifact (Sol Ring / or 1-MV artifact)!
  let mv1Artifact : CardDef := artifact "Tiny Relic" (ManaCost.ofGeneric 1) ""
  let g0 := addPermanent (addToLibraryTop marCardMain mv1Artifact ⟨0⟩)
    ironManTitanOfInnovation ⟨0⟩ ⟨0⟩
  let im := namedPermanent g0 "Iron Man, Titan of Innovation"
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[im.id])
  let g3 := passBoth g2
  -- Treasure created, then optional sacrifice noncreature artifact
  let treas := namedPermanent g3 "Treasure"
  let g4 := match g3.pending with
    | .resolutionChoice p _ => mustApply g3 p (.choosePermanents #[treas.id])
    | _ => g3
  let relicLib := (g4.objects.find? (fun o => o.name == "Tiny Relic" && o.zone == .library ⟨0⟩)).get!
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p (.choosePermanents #[relicLib.id])
    | _ => g4
  let gRes := Idle.settle g5 40
  !onBattlefield gRes "Treasure" &&
    onBattlefield gRes "Tiny Relic" &&
    (namedPermanent gRes "Tiny Relic").status.tapped

end Mtg.Engine.Tests.MarvelUniverse
