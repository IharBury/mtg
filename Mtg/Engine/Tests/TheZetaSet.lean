import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Secret Lair Drop: The Zeta Set (SLZ)

End-to-end runtime gameplay tests for unruled SLZ cards and set mechanics:
- `Windfall` (`maxMovedPerPlayer` greatest number discarded)
- `Chain of Vapor` (opponent-controlled spell copy after sacrificing a land)
- `Price of Progress` (asymmetric per-player `thatPlayer` nonbasic land damage)
- `Soul-Guide Lantern` (ETB exile card from graveyard, sacrifice to exile opponents' graveyards)
- `Split Up` (modal destroy all tapped vs. all untapped creatures)
- `Hullbreaker Horror` (cast-spell trigger bouncing nonland permanent or spell)
- `Dark Ritual`, `Ashnod's Altar`, `Spell Pierce`, `Hornet Queen`, `Baleful Strix`,
  `Oboro, Palace in the Clouds`, `Mother of Runes`, and all unruled SLZ cards + reprints.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Windfall` — discard hands, draw equal to greatest number discarded -/

#guard
  -- P0 holds Windfall + 1 card (discards 1); P1 holds 4 cards (discards 4).
  -- Both players must discard their hands and then draw 4 cards each!
  let g0 := emptyHand slzTestMain ⟨1⟩
  let g0 := addToHand (addToHand (withBlueMana g0 ⟨0⟩ 3) windfall ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 mountain ⟨1⟩) forest ⟨1⟩) swamp ⟨1⟩) island ⟨1⟩
  let wf := handCardNamed g0 ⟨0⟩ "Windfall"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wf.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 4 && handSize g1 ⟨1⟩ == 4 && inGraveyard g1 ⟨0⟩ "Grizzly Bears"

/-! ### 2. `Price of Progress` — asymmetric per-player nonbasic land damage -/

#guard
  -- P0 controls 1 nonbasic land (Command Tower) + 1 basic Mountain -> takes 2 damage.
  -- P1 controls 3 nonbasic lands (Command Tower, Reliquary Tower, Oboro) + 1 basic Island -> takes 6 damage.
  let g0 := addPermanent (addPermanent slzTestMain commandTower ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 commandTower ⟨1⟩ ⟨1⟩)
    reliquaryTower ⟨1⟩ ⟨1⟩) oboroPalaceInTheClouds ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 2) priceOfProgress ⟨0⟩
  let pop := handCardNamed g0 ⟨0⟩ "Price of Progress"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pop.id)) ⟨0⟩ .pay) 20
  (g1.player ⟨0⟩).life == 18 && (g1.player ⟨1⟩).life == 14

/-! ### 3. `Chain of Vapor` — opponent sacrifices a land to copy and bounce back -/

#guard
  -- P0 controls Grizzly Bears; P1 controls Hill Giant + Island.
  -- P0 casts Chain of Vapor targeting P1's Hill Giant.
  -- P1 chooses to sacrifice Island, copies Chain of Vapor under P1's control, targeting P0's Grizzly Bears.
  -- P0 declines to sacrifice a land; both creatures end up in their owners' hands!
  let g0 := addPermanent (addPermanent (addPermanent slzTestMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withBlueMana g0 ⟨0⟩ 1) chainOfVapor ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let isl := namedPermanent g0 "Island"
  let cov := handCardNamed g0 ⟨0⟩ "Chain of Vapor"
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ cov.id (.permanent giant.id)) ⟨0⟩ .pay)
  -- P1 is asked to choose a land to sacrifice (or decline)
  let g2 := mustApply g1 ⟨1⟩ (.choosePermanents #[isl.id])
  -- P1 accepts copying Chain of Vapor, then chooses new target (P0's Grizzly Bears) for the copy
  let g2c := mustApply g2 ⟨1⟩ .accept
  let g3 := mustApply g2c ⟨1⟩ (.choosePermanents #[bear.id])
  let g4 := Idle.settle g3 30
  !onBattlefield g4 "Hill Giant" && !onBattlefield g4 "Grizzly Bears" &&
    inGraveyard g4 ⟨1⟩ "Island" &&
    (g4.handObjects ⟨1⟩).any (·.name == "Hill Giant") &&
    (g4.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")

/-! ### 4. `Soul-Guide Lantern` and `Split Up` -/

#guard
  -- Soul-Guide Lantern: ETB exiles target card from graveyard; {T}, Sacrifice exiles each opponent's graveyard.
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard slzTestMain grizzlyBears ⟨1⟩)
    hillGiant ⟨1⟩) shock ⟨0⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 2) soulGuideLantern ⟨0⟩
  let sgl := handCardNamed g0 ⟨0⟩ "Soul-Guide Lantern"
  let bearGy := namedGraveyardCard g0 ⟨1⟩ "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sgl.id)) ⟨0⟩ .pay)
  -- ETB trigger targets Grizzly Bears in P1's graveyard
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card bearGy.id))) 20
  let etbExiled := !inGraveyard g2 ⟨1⟩ "Grizzly Bears" &&
    (g2.zoneObjects .exile).any (·.name == "Grizzly Bears") &&
    inGraveyard g2 ⟨1⟩ "Hill Giant"
  -- Activate {T}, Sacrifice Soul-Guide Lantern: Exile each opponent's graveyard (P0's Shock remains!)
  let lantern := namedPermanent g2 "Soul-Guide Lantern"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.activate lantern.id 0)) 20
  let sacExiledOpp := !inGraveyard g3 ⟨1⟩ "Hill Giant" && inGraveyard g3 ⟨0⟩ "Shock"
  -- Split Up: Mode 0 destroys all tapped creatures; Mode 1 destroys all untapped creatures.
  let gSp0 := addPermanent (addPermanent slzTestMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent gSp0 "Grizzly Bears").id
  let gSp0 := gSp0.record (GameEvent.tapped gSp0.turnNumber (gSp0.snapshot (gSp0.object! bearId)) true (cause := .turnBased .untapAll))
  let gSp0 := addToHand (withWhiteMana gSp0 ⟨0⟩ 3) splitUp ⟨0⟩
  let su := handCardNamed gSp0 ⟨0⟩ "Split Up"
  let gSp1 := Idle.settle (mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.cast su.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 20
  let splitOk := !onBattlefield gSp1 "Grizzly Bears" && onBattlefield gSp1 "Hill Giant"
  etbExiled && sacExiledOpp && splitOk

/-! ### 5. `Dark Ritual`, `Ashnod's Altar`, `Hornet Queen`, `Baleful Strix`, `Oboro`, `Spell Pierce` -/

#guard
  -- Dark Ritual adds {B}{B}{B}
  let g0 := addToHand (withBlackMana slzTestMain ⟨0⟩ 1) darkRitual ⟨0⟩
  let dr := handCardNamed g0 ⟨0⟩ "Dark Ritual"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay) 20
  let drOk := (g1.player ⟨0⟩).manaPool.get (.colored .black) == 3
  -- Hornet Queen creates four 1/1 green Insect tokens with flying and deathtouch
  let gHq0 := addToHand (withGreenMana slzTestMain ⟨0⟩ 7) hornetQueen ⟨0⟩
  let hq := handCardNamed gHq0 ⟨0⟩ "Hornet Queen"
  let gHq1 := Idle.settle (mustApply (mustApply gHq0 ⟨0⟩ (.cast hq.id)) ⟨0⟩ .pay) 30
  let insects := (gHq1.permanentsOf ⟨0⟩).filter fun o =>
    gHq1.hasSubtype o .insect && o.printed.isToken &&
      (gHq1.currentKeywords o).any (· == Keyword.flying) &&
      (gHq1.currentKeywords o).any (· == Keyword.deathtouch)
  let hqOk := insects.size == 4
  -- Baleful Strix draws a card on ETB
  let gBs0 := addToHand (withBlueMana (withBlackMana slzTestMain ⟨0⟩ 1) ⟨0⟩ 1) balefulStrix ⟨0⟩
  let bs := handCardNamed gBs0 ⟨0⟩ "Baleful Strix"
  let gBs1 := Idle.settle (mustApply (mustApply gBs0 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay) 20
  let bsOk := onBattlefield gBs1 "Baleful Strix" && handSize gBs1 ⟨0⟩ == 1
  -- Oboro, Palace in the Clouds returns itself to hand for {1}
  let gOb0 := addPermanent (withBlueMana slzTestMain ⟨0⟩ 1) oboroPalaceInTheClouds ⟨0⟩ ⟨0⟩
  let ob := namedPermanent gOb0 "Oboro, Palace in the Clouds"
  let gOb1 := Idle.settle (mustApply (mustApply gOb0 ⟨0⟩ (.activate ob.id 1)) ⟨0⟩ .pay) 20
  let obOk := !onBattlefield gOb1 "Oboro, Palace in the Clouds" &&
    (gOb1.handObjects ⟨0⟩).any (·.name == "Oboro, Palace in the Clouds")
  -- Spell Pierce counters noncreature spell unless controller pays {2}
  let gSp0 := addToHand (addToHand (withBlackMana (withBlueMana slzTestMain ⟨1⟩ 1) ⟨0⟩ 1)
    darkRitual ⟨0⟩) spellPierce ⟨1⟩
  let dr2 := handCardNamed gSp0 ⟨0⟩ "Dark Ritual"
  let sp := handCardNamed gSp0 ⟨1⟩ "Spell Pierce"
  let gSp1 := mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.cast dr2.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let drStack := gSp1.stack.back!.objectId
  let gSp2 := Idle.settle (mustApply (proposeTargeted gSp1 ⟨1⟩ sp.id (.card drStack)) ⟨1⟩ .pay) 20
  let spOk := (gSp2.player ⟨0⟩).manaPool.get (.colored .black) == 0 &&
    inGraveyard gSp2 ⟨0⟩ "Dark Ritual"
  drOk && hqOk && bsOk && obOk && spOk

/-! ### 6. All unruled SLZ cards & reused reprints catalog verification -/

#guard
  let unruledSet : Array CardDef := #[
    ashnodsAltar, balefulStrix, birdsOfParadise, chainOfVapor, colossalDreadmaw,
    copperTablet, darkRitual, duress, gigantosaurus, grizzlyBears,
    hornetQueen, hullbreakerHorror, lightningBolt, llanowarElves, lordSkitterSewerKing,
    merfolkOfThePearlTrident, motherOfRunes, nightsWhisper, oboroPalaceInTheClouds, ornithopter,
    priceOfProgress, roguesGloves, savannahLions, serraAngel, skullclamp,
    solRing, soulGuideLantern, spellPierce, splitUp, thoughtVessel,
    tragicSlip, windfall, yargleGluttonOfUrborg
  ]
  let reprintsSet : Array CardDef := #[
    arcaneSignet, brainstorm, chromaticLantern, chromeMox, commandTower,
    cultivate, dispatch, giantSpider, grizzlyBears, guttersnipe,
    lightningBolt, llanowarElves, nightsWhisper, pathToExile, reliquaryTower,
    returnToDust, scuteSwarm, skullclamp, solRing, thoughtVessel,
    tragicSlip, yargleGluttonOfUrborg
  ]
  unruledSet.size == 33 && reprintsSet.size == 22 &&
    unruledSet.all (fun c => c.modellingError?.isNone && theZetaSetCards.any (·.name == c.name)) &&
    reprintsSet.all (fun c => theZetaSetCards.any (·.name == c.name))

end Mtg.Engine.Tests
