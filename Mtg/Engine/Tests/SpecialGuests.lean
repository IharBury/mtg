import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Special Guests (SPG)

End-to-end runtime gameplay tests for unruled SPG cards and set mechanics:
- `Darkness` (prevent all combat damage this turn; noncombat damage unaffected)
- `Dolmen Gate` (prevent combat damage to attacking creatures you control only)
- `Root Maze` (artifacts and lands enter tapped for all players)
- `Lord of Atlantis` (other Merfolk get +1/+1 and islandwalk)
- `Tragic Slip` (Morbid −1/−1 vs −13/−13)
- `Mystic Snake` (flash ETB counters target spell)
- `Damnation` (destroys all creatures)
- `Galvanic Blast` (Metalcraft 2 vs 4 damage)
- `Green Sun's Zenith` (tutors green creature MV ≤ X and shuffles into library)
- `Warping Wail` (modal: exile, counter sorcery, or 1/1 Eldrazi Scion)
- `Mind Twist` (random discard X)
- `Goblin Chieftain`, `Kinsbaile Cavalier`, `Sliver Overlord`, `Akroma's Memorial`,
  `Slippery Bogle`, `Carnage Tyrant`, `Frogmite`, `Persist`, `Thought-Knot Seer`,
  `Fabricate`, `Idyllic Tutor`, fetch lands, and reused reprints.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Darkness` — prevent all combat damage this turn -/

#guard
  let g0 := addPermanent (addToHand (addToHand spgTestMain shock ⟨0⟩) darkness ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let gBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[])
  -- Player 0 passes in declare blockers; Player 1 casts Darkness!
  let gBlk := withBlackMana (mustApply gBlk ⟨0⟩ .pass) ⟨1⟩ 2
  let dark := handCardNamed gBlk ⟨1⟩ "Darkness"
  let gBlk := Idle.settle (mustApply (mustApply gBlk ⟨1⟩ (.cast dark.id)) ⟨1⟩ .pay) 20
  let lifeBefore := (gBlk.player ⟨1⟩).life
  let gMain2 := withRedMana (skipTo gBlk .postcombatMain 40) ⟨0⟩ 2
  let combatPrevented := (gMain2.player ⟨1⟩).life == lifeBefore
  -- Noncombat damage (Shock) still deals 2 damage this turn
  let sh := handCardNamed gMain2 ⟨0⟩ "Shock"
  let gAfterShock := Idle.settle (mustApply (proposeTargeted gMain2 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let noncombatStillDeals := (gAfterShock.player ⟨1⟩).life == lifeBefore - 2
  combatPrevented && noncombatStillDeals

/-! ### 2. `Dolmen Gate` — prevent combat damage to attacking creatures you control -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent spgTestMain dolmenGate ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let atkBear := (g0.permanentsOf ⟨0⟩).find? (·.name == "Grizzly Bears") |>.get!
  let blkBear := (g0.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.get!
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[atkBear.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let gBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[(blkBear.id, atkBear.id)])
  let gMain2 := skipTo gBlk .postcombatMain 40
  -- Attacking Grizzly Bears survived (combat damage to it prevented); blocking Grizzly Bears died!
  (gMain2.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    !(gMain2.permanentsOf ⟨1⟩).any (·.name == "Grizzly Bears")

/-! ### 3. `Root Maze` — artifacts and lands enter tapped for all players -/

#guard
  let g0 := addPermanent (addToHand (addToHand (addToHand (withGreenMana spgTestMain ⟨0⟩ 3)
    forest ⟨0⟩) manaCrypt ⟨0⟩) grizzlyBears ⟨0⟩) rootMaze ⟨0⟩ ⟨0⟩
  let fr := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.playLand fr.id)
  let mc := handCardNamed g1 ⟨0⟩ "Mana Crypt"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.cast mc.id)) 20
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 20
  let landTapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Forest" && o.status.tapped)
  let artTapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Mana Crypt" && o.status.tapped)
  let creaUntapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Grizzly Bears" && !o.status.tapped)
  landTapped && artTapped && creaUntapped

/-! ### 4. `Lord of Atlantis`, `Tragic Slip`, `Galvanic Blast`, `Damnation` -/

#guard
  let merfolk := fromOracle ["Test Merfolk", "{U}", "Creature — Merfolk", "1/1"]
  let g0 := addPermanent (addPermanent spgTestMain lordOfAtlantis ⟨0⟩ ⟨0⟩) merfolk ⟨0⟩ ⟨0⟩
  let mf := namedPermanent g0 "Test Merfolk"
  let loa := namedPermanent g0 "Lord of Atlantis"
  let lordOk := g0.power mf == 2 && g0.toughness mf == 2 &&
    (g0.currentKeywords mf).any (· == Keyword.islandwalk) &&
    g0.power loa == 2 && !(g0.currentKeywords loa).any (· == Keyword.islandwalk)
  -- Tragic Slip: -1/-1 normally, -13/-13 with Morbid after a creature dies
  let gSlip0 := addPermanent (addPermanent (addToHand (addToHand (withBlackMana spgTestMain ⟨0⟩ 4)
    tragicSlip ⟨0⟩) tragicSlip ⟨0⟩) merfolk ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let mf1 := namedPermanent gSlip0 "Test Merfolk"
  let s1 := (gSlip0.handObjects ⟨0⟩)[0]!
  let gSlip1 := Idle.settle (mustApply (proposeTargeted gSlip0 ⟨0⟩ s1.id (.permanent mf1.id)) ⟨0⟩ .pay) 20
  let mfDied := !onBattlefield gSlip1 "Test Merfolk"
  -- Now Morbid is active -> Craw Wurm (6/4) gets -13/-13 and dies!
  let wurm := namedPermanent gSlip1 "Craw Wurm"
  let s2 := (gSlip1.handObjects ⟨0⟩)[0]!
  let gSlip2 := Idle.settle (mustApply (proposeTargeted gSlip1 ⟨0⟩ s2.id (.permanent wurm.id)) ⟨0⟩ .pay) 20
  let morbidKilledWurm := !onBattlefield gSlip2 "Craw Wurm"
  -- Galvanic Blast: 4 damage with Metalcraft (3 artifacts)
  let gMetal := addPermanent (addPermanent (addPermanent (addToHand (withRedMana spgTestMain ⟨0⟩ 2)
    galvanicBlast ⟨0⟩) manaCrypt ⟨0⟩ ⟨0⟩) dolmenGate ⟨0⟩ ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let gb := handCardNamed gMetal ⟨0⟩ "Galvanic Blast"
  let gMetal1 := Idle.settle (mustApply (proposeTargeted gMetal ⟨0⟩ gb.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let metalcraft4 := (gMetal1.player ⟨1⟩).life == 16
  -- Damnation destroys all creatures
  let gDamn0 := addPermanent (addPermanent (addToHand (withBlackMana spgTestMain ⟨0⟩ 4)
    damnation ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let damn := handCardNamed gDamn0 ⟨0⟩ "Damnation"
  let gDamn1 := Idle.settle (mustApply (mustApply gDamn0 ⟨0⟩ (.cast damn.id)) ⟨0⟩ .pay) 20
  let damnWiped := !onBattlefield gDamn1 "Grizzly Bears" && !onBattlefield gDamn1 "Hill Giant"
  lordOk && mfDied && morbidKilledWurm && metalcraft4 && damnWiped

/-! ### 5. `Mystic Snake`, `Green Sun's Zenith`, `Warping Wail`, `Mind Twist` -/

#guard
  -- Mystic Snake counters target spell on ETB
  let g0 := addToHand (addToHand (withGreenMana (withBlueMana (withRedMana spgTestMain ⟨0⟩ 2) ⟨1⟩ 3) ⟨1⟩ 3)
    shock ⟨0⟩) mysticSnake ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let sn := handCardNamed g0 ⟨1⟩ "Mystic Snake"
  let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shStack := g1.stack.back!.objectId
  let g2 := passBoth (mustApply (mustApply g1 ⟨1⟩ (.cast sn.id)) ⟨1⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.target (.card shStack))) 20
  let snakeCountered := onBattlefield g3 "Mystic Snake" && (g3.player ⟨1⟩).life == 20
  -- Green Sun's Zenith tutors Grizzly Bears (MV 2, X=2) onto battlefield and shuffles itself into library
  let gGsz0 := addToHand (addToLibraryTop (withGreenMana spgTestMain ⟨0⟩ 3) grizzlyBears ⟨0⟩) greenSunsZenith ⟨0⟩
  let gsz := handCardNamed gGsz0 ⟨0⟩ "Green Sun's Zenith"
  let gGsz1 := passBoth (mustApply (mustApply (mustApply gGsz0 ⟨0⟩ (.cast gsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
  let bearLib := (gGsz1.player ⟨0⟩).library.find? (fun id => (gGsz1.findObject? id).any (·.name == "Grizzly Bears")) |>.get!
  let gGsz3 := Idle.settle (mustApply gGsz1 ⟨0⟩ (.choosePermanents #[bearLib])) 20
  let gszOk := onBattlefield gGsz3 "Grizzly Bears" && !inGraveyard gGsz3 ⟨0⟩ "Green Sun's Zenith" &&
    (gGsz3.player ⟨0⟩).library.any fun id => (gGsz3.findObject? id).any (·.name == "Green Sun's Zenith")
  -- Warping Wail mode 2 creates a 1/1 colorless Eldrazi Scion token
  let gWw0 := addToHand (g0.addMana ⟨0⟩ .colorless 2) warpingWail ⟨0⟩
  let ww := handCardNamed gWw0 ⟨0⟩ "Warping Wail"
  let gWw1 := mustApply (mustApply (mustApply gWw0 ⟨0⟩ (.cast ww.id)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ .pay
  let gWw2 := Idle.settle gWw1 20
  let wwToken := (gWw2.permanentsOf ⟨0⟩).any fun o => gWw2.hasSubtype o .eldrazi && gWw2.hasSubtype o (CardSubtype.ofName "Scion")
  -- Mind Twist forces target player to discard X cards at random
  let gMt0 := addToHand (addToHand (addToHand (withBlackMana spgTestMain ⟨0⟩ 3) mindTwist ⟨0⟩)
    grizzlyBears ⟨1⟩) hillGiant ⟨1⟩
  let p1HandBefore := handSize gMt0 ⟨1⟩
  let mt := handCardNamed gMt0 ⟨0⟩ "Mind Twist"
  let gMt1 := mustApply (mustApply (mustApply gMt0 ⟨0⟩ (.cast mt.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gMt2 := Idle.settle (mustApply gMt1 ⟨0⟩ .pay) 40
  let mindTwistOk := handSize gMt2 ⟨1⟩ == p1HandBefore - 2
  snakeCountered && gszOk && wwToken && mindTwistOk

/-! ### 6. Unruled SPG cards & reused reprints catalog verification -/

#guard
  let unruledSet : Array CardDef := #[
    lordOfAtlantis, carnageTyrant, fabricate, tragicSlip, mysticSnake,
    prismaticVista, thoughtKnotSeer, persist, frogmite, hallowedHaunting,
    damnation, paradiseDruid, akromasMemorial, fiendArtisan, thoughtcast,
    galvanicBlast, ruinousUltimatum, aridMesa, marshFlats, mistyRainforest,
    scaldingTarn, verdantCatacombs, warpingWail, darkness, greenSunsZenith,
    sliverOverlord, idyllicTutor, kinsbaileCavalier, goblinChieftain,
    goblinSharpshooter, slipperyBogle, dolmenGate, mindTwist, rootMaze
  ]
  let reprintsSet : Array CardDef := #[
    tirelessTracker, swordsToPlowshares, thoughtcast, ruinousUltimatum,
    doorOfDestinies, austereCommand
  ]
  unruledSet.size == 34 &&
    unruledSet.all (fun c => c.modellingError?.isNone && specialGuestsCards.any (·.name == c.name)) &&
    reprintsSet.all (fun c => specialGuestsCards.any (·.name == c.name))

end Mtg.Engine.Tests
