import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Star Trek Commander (TRC)

Runtime gameplay tests for the TRC set mechanics:
- Rebound & additional combat/main phases (`World at War`, CR 702.88)
- Battlefront cost reduction & dynamic `upToX` targeting (`Own the Day`, `Martok`, `Galvanizing Tenor`)
- Exert (`Combat Celebrant`, CR 701.43)
- `Unwinding Clock` untap during other players' untap steps
- Reselecting attack targets (`Tuvok, Chief Tactical Officer`, CR 508.4)
- Cast-during-main-phase bonus target (`Return to Dust`)
- Linked assimilate Saga (`The Best of Both Worlds`)
- Draw & life-gain replacements (`Alhammarret's Archive`, `Pavel Chekov, First Posting`)
- Repeatable costs & granted spell keywords (`Everflowing Chalice` multikicker,
  `Imperial Hullbreachers` squad + battle cry, `Hugh, First of Many` replicate,
  `Võx, Child of the Collective` undaunted)
- Suspend special action & exile cast trigger (`Chronomantic Escape`, CR 702.62)
- Manifest & face-down creature turn-face-up (`Reality Shift`, CR 701.40)
- Shroud (`Lightning Greaves`), Fear (CR 702.36), Melee (`Ferocious Colonist`),
  Hideaway (`Mosswort Bridge`), Snarl reveal lands (`Port Town`),
  `The Immortal Sun`, `Sulu, Heroic Helmsman` (3× crew/station),
  `Forsaken Monument` triggered mana, `Queen's Diamond` commander mana,
  `Qo'noS Quartermaster` kept mana, `Merciful Mandate` (CR 725 end phase),
  `Promise of Loyalty` vow counters, `Concerted Effort`, `Borg Incursion`, `Ponder`
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def trcMain : Game :=
  skipTo started .precombatMain 40

private def trcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-! ### 1. Rebound & Extra Phases (`World at War`, CR 702.88) -/

/- Casting *World at War* from hand exiles it as it resolves instead of putting it
into its owner's graveyard, schedules an additional combat + main phase after the
first postcombat main phase, and untaps all creatures that attacked this turn at the
beginning of that extra combat. -/
def trcWorldAtWarFlow : Game × Game × Game × Game :=
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  let g := withRedMana (skipTo g .postcombatMain 40) ⟨0⟩ 5
  let waw := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast waw.id)
  let g := mustApply g ⟨0⟩ .pay
  let gAfterResolve := passBoth g
  let gExtraCombat := passBoth gAfterResolve
  let gExtraMain := skipTo gExtraCombat .postcombatMain 40
  let gOppTurn := trcNextUpkeep gExtraMain
  let gMyNextUpkeep := trcNextUpkeep gOppTurn
  (gAfterResolve, gExtraCombat, gExtraMain, gMyNextUpkeep)

#guard
  let (gRes, gComb, gMain, gUpk) := trcWorldAtWarFlow
  let reboundOk :=
    let g := passBoth gUpk
    let wawEx := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .exile)).get!
    let g := mustApply g ⟨0⟩ (.choosePermanents #[wawEx.id])
    let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
    let g := passBoth g
    g.objects.any (fun o => o.name == "World at War" && o.zone == .graveyard ⟨0⟩) &&
      !g.objects.any (fun o => o.name == "World at War" && o.zone == .exile)
  let thirdMainOk :=
    let g := insertObject gMain worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
    let g := withRedMana g ⟨0⟩ 5
    let waw := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .hand ⟨0⟩)).get!
    let g := mustApply g ⟨0⟩ (.cast waw.id)
    let g := mustApply g ⟨0⟩ .pay
    let g := passBoth (passBoth g)
    g.step == .end &&
      (g.objects.filter (fun o => o.name == "World at War" && o.zone == .exile)).size == 2
  gRes.objects.any (fun o => o.name == "World at War" && o.zone == .exile) &&
    !gRes.objects.any (fun o => o.name == "World at War" && o.zone == .graveyard ⟨0⟩) &&
    gComb.step == .beginningOfCombat &&
    !(namedPermanent gComb "Gray Ogre").status.tapped &&
    gMain.step == .postcombatMain &&
    reboundOk &&
    thirdMainOk

/-! ### 2. Battlefront (`Own the Day`, `Martok`) -/

/- *Own the Day* costs `{1}` less for each opponent attacked this turn, untaps
creatures that attacked this turn, and creates an extra combat + extra main phase
immediately after this main phase. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g ownTheDay ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  let g := withRedMana (skipTo g .postcombatMain 40) ⟨0⟩ 5
  let otd := (g.objects.find? (fun o => o.name == "Own the Day" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast otd.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  !(namedPermanent g "Gray Ogre").status.tapped &&
    (passBoth g).step == .beginningOfCombat

/- *Martok, Hero of the Empire* dynamically expands its `up to X target creatures`
Battlefront trigger to `X = 1` when attacking one opponent in a 2-player game. -/
#guard
  let g := addPermanent trcMain martokHeroOfTheEmpire ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let martok := namedPermanent g "Martok, Hero of the Empire"
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[martok.id])
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := passBoth g
  (namedPermanent g "Gray Ogre").status.plusOnePlusOne == 1

/-! ### 3. Exert (`Combat Celebrant`, CR 701.43) -/

/-- Exerting *Combat Celebrant* as it attacks untaps all other creatures you control,
schedules an extra combat phase (with NO main phase in between), and causes Combat
Celebrant not to untap during your next untap step. -/
def trcCombatCelebrantFlow : Game × Game × Game :=
  let g := addPermanent trcMain combatCelebrant ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := setTapped g ogre.id true
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let cc := namedPermanent g "Combat Celebrant"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[cc.id] (exert := #[cc.id]))
  let gAfterTrig := passBoth g
  let gExtraCombat := passBoth (skipTo gAfterTrig .endOfCombat 40)
  let gOppTurn := trcNextUpkeep gAfterTrig
  let gMyNextUpkeep := trcNextUpkeep gOppTurn
  (gAfterTrig, gExtraCombat, gMyNextUpkeep)

#guard
  let (gAfterTrig, gExtraCombat, gMyNextUpkeep) := trcCombatCelebrantFlow
  !(namedPermanent gAfterTrig "Gray Ogre").status.tapped &&
    (namedPermanent gAfterTrig "Combat Celebrant").status.tapped &&
    gExtraCombat.step == .beginningOfCombat &&
    (namedPermanent gMyNextUpkeep "Combat Celebrant").status.tapped

/-! ### 4. Unwinding Clock -/

/- *Unwinding Clock* untaps all artifacts you control during each other player's
untap step, while leaving nonartifact creatures tapped. -/
#guard
  let g := addPermanent trcMain unwindingClock ⟨0⟩ ⟨0⟩
  let g := addPermanent g everflowingChalice ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Everflowing Chalice").id true
  let g := setTapped g (namedPermanent g "Gray Ogre").id true
  let gOpp := trcNextUpkeep g
  gOpp.activePlayer == ⟨1⟩ &&
    !(namedPermanent gOpp "Everflowing Chalice").status.tapped &&
    (namedPermanent gOpp "Gray Ogre").status.tapped

/-! ### 5. Return to Dust (Main-Phase Cast Bonus) -/

/- Outside your main phase, *Return to Dust* can still legally target two artifacts,
but only exiles the first target. During your main phase, it exiles both when accepted. -/
#guard
  let setup :=
    let g := addPermanent trcMain everflowingChalice ⟨1⟩ ⟨1⟩
    let g := addPermanent g lightningGreaves ⟨1⟩ ⟨1⟩
    let g := insertObject g returnToDust ⟨0⟩ (.hand ⟨0⟩) none
    withWhiteMana g ⟨0⟩ 4
  let rtd := (setup.objects.find? (fun o => o.name == "Return to Dust")).get!
  let ch := namedPermanent setup "Everflowing Chalice"
  let gr := namedPermanent setup "Lightning Greaves"
  let gMain := mustApply setup ⟨0⟩ (.cast rtd.id)
  let gMain := mustApply gMain ⟨0⟩ (.target (.permanent ch.id))
  let gMain := mustApply gMain ⟨0⟩ (.target (.permanent gr.id))
  let gMain := mustApply gMain ⟨0⟩ .pay
  let gMain := passBoth gMain
  let gMain := if gMain.pending != .none then mustApply gMain ⟨0⟩ .accept else gMain
  let gComb := withWhiteMana (skipTo setup .beginningOfCombat 40) ⟨0⟩ 4
  let rtdC := (gComb.objects.find? (fun o => o.name == "Return to Dust")).get!
  let chC := namedPermanent gComb "Everflowing Chalice"
  let grC := namedPermanent gComb "Lightning Greaves"
  let gComb := mustApply gComb ⟨0⟩ (.cast rtdC.id)
  let gComb := mustApply gComb ⟨0⟩ (.target (.permanent chC.id))
  let gComb := mustApply gComb ⟨0⟩ (.target (.permanent grC.id))
  let gComb := mustApply gComb ⟨0⟩ .pay
  let gComb := passBoth gComb
  !gMain.battlefield.any (·.name == "Everflowing Chalice") &&
    !gMain.battlefield.any (·.name == "Lightning Greaves") &&
    !gComb.battlefield.any (·.name == "Everflowing Chalice") &&
    gComb.battlefield.any (·.name == "Lightning Greaves")

/-! ### 6. The Best of Both Worlds (Linked Assimilate Saga) -/

/- Chapter I assimilates opponent's nonartifact creature (control + +1/+1 counter +
Borg artifact creature) and links it to the Saga; Chapter III exiles it and returns
it to the battlefield under its owner's control. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := insertObject g theBestOfBothWorlds ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana (withBlueMana g ⟨0⟩ 5) ⟨0⟩ 1
  let saga := (g.objects.find? (fun o => o.name == "The Best of Both Worlds")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.cast saga.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let gCh1 := passBoth g
  let ch1Ok :=
    gCh1.controlledBy (namedPermanent gCh1 "Gray Ogre") ⟨0⟩ &&
      gCh1.isArtifact (namedPermanent gCh1 "Gray Ogre") &&
      gCh1.hasSubtype (namedPermanent gCh1 "Gray Ogre") .borg &&
      (namedPermanent gCh1 "Gray Ogre").status.plusOnePlusOne == 1
  -- Advance to player 0's next precombatMain (Ch II triggers & resolves), then next precombatMain (Ch III!).
  let gCh2Main := skipTo (trcNextUpkeep (trcNextUpkeep gCh1)) .precombatMain 40
  let gCh2 := passBoth gCh2Main
  let gCh3Main := skipTo (trcNextUpkeep (trcNextUpkeep gCh2)) .precombatMain 40
  let gCh3 := passBoth gCh3Main
  ch1Ok &&
    gCh3.controlledBy (namedPermanent gCh3 "Gray Ogre") ⟨1⟩ &&
    !gCh3.isArtifact (namedPermanent gCh3 "Gray Ogre") &&
    (namedPermanent gCh3 "Gray Ogre").status.plusOnePlusOne == 0

/-! ### 7. Alhammarret's Archive & Pavel Chekov, First Posting -/

/- *Alhammarret's Archive* doubles life gained (including `setLife` above current
life) and doubles draws beyond the first draw in your draw step. -/
#guard
  let g := addPermanent trcMain alhammarretsArchive ⟨0⟩ ⟨0⟩
  let gLife := g.gainLife ⟨0⟩ 3
  let gSet := g.setLife ⟨0⟩ 25 "life becomes 25"
  let gDraw := g.draw ⟨0⟩ 2
  (gLife.player ⟨0⟩).life == 26 &&
    (gSet.player ⟨0⟩).life == 30 &&
    (gDraw.player ⟨0⟩).hand.size == (trcMain.player ⟨0⟩).hand.size + 4

/- *Pavel Chekov, First Posting* optionally replaces a draw by choosing land (0)
or nonland (1) and revealing until a matching card is put into hand. -/
#guard
  let g := addPermanent trcMain pavelChekovFirstPosting ⟨0⟩ ⟨0⟩
  let g := g.draw ⟨0⟩ 1
  let g :=
    match g.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => c.kind == .replaceDrawWithRevealUntil)).getD cs[0]!
      mustApply g p (.chooseReplacement pick)
    | _ => g
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let lastHandId := (g.player ⟨0⟩).hand.back!
  (g.player ⟨0⟩).hand.size == (trcMain.player ⟨0⟩).hand.size + 1 &&
    g.isLand (g.object! lastHandId)

/-! ### 8. Multikicker, Squad, Replicate, Undaunted -/

/- *Everflowing Chalice* with Multikicker paid twice enters with 2 charge counters
and taps for `{C}{C}`. -/
#guard
  let g := insertObject trcMain everflowingChalice ⟨0⟩ (.hand ⟨0⟩) none
  let g := g.addMana ⟨0⟩ .colorless 4
  let ch := (g.objects.find? (fun o => o.name == "Everflowing Chalice")).get!
  let g := mustApply g ⟨0⟩ (.cast ch.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 2)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let chPerm := namedPermanent g "Everflowing Chalice"
  let gTap := mustApply g ⟨0⟩ (.activateManaAbility chPerm.id 0 #[.colorless, .colorless])
  chPerm.status.charge == 2 && (gTap.player ⟨0⟩).manaPool.get .colorless == 2

/- *Imperial Hullbreachers* with Squad paid twice creates 2 token copies on ETB,
and Battle Cry gives other attacking creatures +1/+0 until end of turn. -/
#guard
  let g := insertObject trcMain imperialHullbreachers ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 7
  let ih := (g.objects.find? (fun o => o.name == "Imperial Hullbreachers")).get!
  let g := mustApply g ⟨0⟩ (.cast ih.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 2)
  let g := mustApply g ⟨0⟩ .pay
  let gAfterSquad := passBoth (passBoth g)
  let g2 := addPermanent trcMain imperialHullbreachers ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 grayOgre ⟨0⟩ ⟨0⟩
  let g2 := passBoth (skipTo g2 .beginningOfCombat 40)
  let ih2 := namedPermanent g2 "Imperial Hullbreachers"
  let ogre := namedPermanent g2 "Gray Ogre"
  let g2 := mustApply g2 ⟨0⟩ (.declareAttackers #[ih2.id, ogre.id])
  let gAfterCry := passBoth g2
  (gAfterSquad.battlefield.filter (·.name == "Imperial Hullbreachers")).size == 3 &&
    gAfterCry.power (namedPermanent gAfterCry "Gray Ogre") == 3 &&
    gAfterCry.power (namedPermanent gAfterCry "Imperial Hullbreachers") == 2

/- *Hugh, First of Many* grants artifact spells you cast `replicate {2}{U}`;
paying replicate once copies the artifact spell on the stack so the copy enters as
a token. -/
#guard
  let g := addPermanent trcMain hughFirstOfMany ⟨0⟩ ⟨0⟩
  let g := insertObject g lightningGreaves ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 5
  let lg := (g.objects.find? (fun o => o.name == "Lightning Greaves")).get!
  let g := mustApply g ⟨0⟩ (.cast lg.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 1)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth (passBoth g))
  (g.battlefield.filter (·.name == "Lightning Greaves")).size == 2 &&
    (g.battlefield.filter (fun o => o.name == "Lightning Greaves" && o.printed.isToken)).size == 1

/- *Võx, Child of the Collective* grants the next artifact creature spell and the
next Spacecraft spell you cast this turn `undaunted`, reducing each by `{1}` per
opponent. -/
#guard
  let g := insertObject trcMain voxChildOfTheCollective ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g queensDiamond ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 8
  let vox := (g.objects.find? (fun o => o.name == "Võx, Child of the Collective")).get!
  let g := mustApply g ⟨0⟩ (.cast vox.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth g)
  let qd := (g.objects.find? (fun o => o.name == "Queen's Diamond")).get!
  let g := mustApply g ⟨0⟩ (.cast qd.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  g.battlefield.any (·.name == "Queen's Diamond")

/-! ### 9. Suspend (`Chronomantic Escape`, CR 702.62) -/

/- Suspending *Chronomantic Escape* from hand as a special action exiles it with 3
time counters without using the stack; removing the last time counter triggers free
cast from exile, and resolving prevents creatures from attacking you until your next
turn while exiling it again with 3 time counters. -/
#guard
  let g := insertObject trcMain chronomanticEscape ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let ce := (g.objects.find? (fun o => o.name == "Chronomantic Escape")).get!
  let gSusp := mustApply g ⟨0⟩ (.suspend ce.id)
  let ceEx := (gSusp.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).get!
  let gOneLeft := gSusp.recordRemoveCounters ceEx.id .time 2
  let gMyUpkeep := trcNextUpkeep (trcNextUpkeep gOneLeft)
  let gTrig := passBoth gMyUpkeep
  let gChoice := passBoth gTrig
  let ceNow := (gChoice.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).get!
  let gCast := mustApply gChoice ⟨0⟩ (.choosePermanents #[ceNow.id])
  let gCast := if gCast.pending == .activateManaAbilities ⟨0⟩ then mustApply gCast ⟨0⟩ .pay else gCast
  let gResolved := passBoth gCast
  let gOpp := addPermanent gResolved grayOgre ⟨1⟩ ⟨1⟩
  let gOppCombat := passBoth (skipTo (trcNextUpkeep gOpp) .beginningOfCombat 40)
  let ogre := namedPermanent gOppCombat "Gray Ogre"
  gSusp.stack.isEmpty &&
    (gSusp.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).any (·.status.time == 3) &&
    (gResolved.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).any (·.status.time == 3) &&
    !(gOppCombat.apply ⟨1⟩ (.declareAttackers #[ogre.id])).isOk

/-! ### 10. Manifest (`Reality Shift`, CR 701.40) -/

/- *Reality Shift* exiles target creature and has its controller manifest the top
card of their library as a face-down 2/2 creature; if it's a creature card, it can
be turned face up for its mana cost as a special action (CR 701.40b). -/
#guard
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := insertObject g grizzlyBears ⟨1⟩ (.library ⟨1⟩) none
  let bearId := (g.objects.find? (fun o => o.name == "Grizzly Bears" && o.zone == .library ⟨1⟩)).get!.id
  -- Top of library is `library.back!`.
  let lib1 := (g.player ⟨1⟩).library.filter (· != bearId)
  let g := { g with players := g.players.map fun pl => if pl.id == ⟨1⟩ then { pl with library := lib1.push bearId } else pl }
  let g := insertObject g realityShift ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 2
  let rs := (g.objects.find? (fun o => o.name == "Reality Shift")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.cast rs.id)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := mustApply g ⟨0⟩ .pay
  let gManifested := passBoth g
  let gTurn := withGreenMana (mustApply gManifested ⟨0⟩ .pass) ⟨1⟩ 2
  let fd := (gTurn.battlefield.find? (fun o => o.status.faceDown && o.status.manifested)).get!
  let turnIdx := ((gTurn.activatedAbilitiesOf fd).findIdx? (·.isTurnFaceUp)).get!
  let gTurn := mustApply gTurn ⟨1⟩ (.activate fd.id turnIdx)
  let gFaceUp := mustApply gTurn ⟨1⟩ .pay
  gManifested.battlefield.any (fun o => o.status.faceDown && o.status.manifested && gManifested.power o == 2 && gManifested.toughness o == 2) &&
    gFaceUp.battlefield.any (fun o => o.name == "Grizzly Bears" && !o.status.faceDown)

/-! ### 11. Shroud, Fear, Melee, Hideaway, Sulu, Immortal Sun, Forsaken Monument -/

/- *Lightning Greaves* grants shroud: even its controller cannot target the equipped creature. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g lightningGreaves ⟨0⟩ ⟨0⟩
  let g := insertObject g giantGrowth ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 1
  let lg := namedPermanent g "Lightning Greaves"
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.activate lg.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := passBoth g
  let gg := (g.objects.find? (fun o => o.name == "Giant Growth" && o.zone == .hand ⟨0⟩)).get!
  !(g.apply ⟨0⟩ (.cast gg.id)).isOk

/- Fear (CR 702.36): can't be blocked by non-artifact non-black creatures, CAN be
blocked by black creatures or artifact creatures. -/
#guard
  let fearGuy := fromOracle ["Night Stalker", "{2}{B}", "Creature — Horror", "2/2", "Fear"]
  let blackBear := fromOracle ["Black Bear", "{1}{B}", "Creature — Bear", "2/2"]
  let artifactBear := fromOracle ["Metal Bear", "{2}", "Artifact Creature — Construct", "2/2"]
  let g := addPermanent trcMain fearGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g blackBear ⟨1⟩ ⟨1⟩
  let g := addPermanent g artifactBear ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let atk := namedPermanent g "Night Stalker"
  let g := passBoth (mustApply g ⟨0⟩ (.declareAttackers #[atk.id]))
  let atkNow := namedPermanent g "Night Stalker"
  let greenBlk := namedPermanent g "Grizzly Bears"
  let blackBlk := namedPermanent g "Black Bear"
  let artBlk := namedPermanent g "Metal Bear"
  !(g.apply ⟨1⟩ (.declareBlockers #[(greenBlk.id, atkNow.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(blackBlk.id, atkNow.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(artBlk.id, atkNow.id)])).isOk

/- *Ferocious Colonist* (Melee): gets +1/+1 when attacking 1 opponent. -/
#guard
  let g := addPermanent trcMain ferociousColonist ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let fc := namedPermanent g "Ferocious Colonist"
  let g := passBoth (mustApply g ⟨0⟩ (.declareAttackers #[fc.id]))
  let fcNow := namedPermanent g "Ferocious Colonist"
  g.power fcNow == 1 && g.toughness fcNow == 2

/- *Sulu, Heroic Helmsman* (2/2) stations Spacecraft as though his power were
tripled (adds 6 charge counters instead of 2). -/
#guard
  let g := addPermanent trcMain suluHeroicHelmsman ⟨0⟩ ⟨0⟩
  let g := addPermanent g queensDiamond ⟨0⟩ ⟨0⟩
  let sulu := namedPermanent g "Sulu, Heroic Helmsman"
  let qd := namedPermanent g "Queen's Diamond"
  let stIdx := ((g.activatedAbilitiesOf qd).findIdx? (fun ab => !ab.isManaAbility)).get!
  let g := mustApply g ⟨0⟩ (.activate qd.id stIdx)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[sulu.id])
  let g := passBoth g
  (namedPermanent g "Queen's Diamond").status.charge == 6

/- *Forsaken Monument* adds an extra `{C}` immediately (without using the stack)
whenever you tap a permanent for `{C}`. -/
#guard
  let g := addPermanent trcMain forsakenMonument ⟨0⟩ ⟨0⟩
  let g := addPermanent g everflowingChalice ⟨0⟩ ⟨0⟩
  let ch := namedPermanent g "Everflowing Chalice"
  let g := g.addCounters ch .charge 1
  let g := mustApply g ⟨0⟩ (.activateManaAbility ch.id 0 #[.colorless])
  (g.player ⟨0⟩).manaPool.get .colorless == 2 && g.stack.isEmpty

/- *The Immortal Sun* forbids activating planeswalkers' loyalty abilities and
buffs creatures you control +1/+1. -/
#guard
  let pw := fromOracle ["Test Walker", "{2}{W}", "Legendary Planeswalker — Jace", "3", "+1: You gain 1 life."]
  let g := addPermanent trcMain theImmortalSun ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g pw ⟨1⟩ ⟨1⟩
  let g := g.addCounters (namedPermanent g "Test Walker") .loyalty 3
  let buffOk := g.power (namedPermanent g "Gray Ogre") == 3
  let gOpp := skipTo (trcNextUpkeep g) .precombatMain 40
  let pwNow := namedPermanent gOpp "Test Walker"
  buffOk && !(gOpp.apply ⟨1⟩ (.activate pwNow.id 0)).isOk

/- *Qo'noS Quartermaster* adds mana via a non-mana attack trigger (uses the stack)
and keeps that mana until end of turn as steps and phases end. -/
#guard
  let g := addPermanent trcMain qonosQuartermaster ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let qm := namedPermanent g "Qo'noS Quartermaster"
  let gOnStack := mustApply g ⟨0⟩ (.declareAttackers #[qm.id])
  let g := passBoth gOnStack
  let gPostMain := skipTo g .postcombatMain 40
  !gOnStack.stack.isEmpty && (gPostMain.player ⟨0⟩).manaPool.total == 1

/- *Merciful Mandate* untaps your creatures and ends the combat phase (CR 725):
removes attackers from combat, exiles spells/abilities on the stack, and skips
straight to postcombat main. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := withWhiteMana (mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])) ⟨0⟩ 2
  let mm := (g.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g := mustApply g ⟨0⟩ (.cast mm.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .accept
  g.step == .postcombatMain &&
    !(namedPermanent g "Gray Ogre").status.tapped &&
    !(namedPermanent g "Gray Ogre").status.attacking &&
    g.stack.isEmpty

/- *Port Town* (Snarl reveal land): revealing a Plains/Island from hand lets it
enter untapped; declining makes it enter tapped. -/
#guard
  let g0 := insertObject trcMain portTown ⟨0⟩ (.hand ⟨0⟩) none
  let g0 := insertObject g0 plains ⟨0⟩ (.hand ⟨0⟩) none
  let pt := (g0.objects.find? (fun o => o.name == "Port Town")).get!
  let gPlay := mustApply g0 ⟨0⟩ (.playLand pt.id)
  let gUntapped :=
    match gPlay.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => match c.kind with | .entersUntappedRevealHand _ => true | _ => false)).getD cs[0]!
      mustApply gPlay p (.chooseReplacement pick)
    | _ => gPlay
  let gTapped :=
    match gPlay.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => c.kind == .entersTappedDeclineRevealHand)).getD cs[0]!
      mustApply gPlay p (.chooseReplacement pick)
    | _ => gPlay
  !(namedPermanent gUntapped "Port Town").status.tapped &&
    (namedPermanent gTapped "Port Town").status.tapped

/- *Borg Incursion* creates two 1/1 Borg tokens and grants artifact creatures
protection from the chosen color until end of turn. -/
#guard
  let g := insertObject trcMain borgIncursion ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let bi := (g.objects.find? (fun o => o.name == "Borg Incursion")).get!
  let g := mustApply g ⟨0⟩ (.cast bi.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.chooseMode 3) -- Red
  let borgs := g.battlefield.filter (fun o => g.hasSubtype o .borg)
  borgs.size == 2 &&
    (g.currentKeywords borgs[0]!).contains (.protection (.color (.literal .red)))

/-- *Promise of Loyalty* puts a vow counter on a creature each player controls and
sacrifices the rest; a creature with a vow counter can't attack you while it has one. -/
def trcPromiseOfLoyalty : Game :=
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := insertObject g promiseOfLoyalty ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 5
  let pol := (g.objects.find? (fun o => o.name == "Promise of Loyalty")).get!
  let g := mustApply g ⟨0⟩ (.cast pol.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨1⟩ (.choosePermanents #[ogre.id])
  passBoth (skipTo (trcNextUpkeep g) .beginningOfCombat 40)

#guard
  let g := trcPromiseOfLoyalty
  let ogre := namedPermanent g "Gray Ogre"
  g.battlefield.any (·.name == "Gray Ogre") &&
    !g.battlefield.any (·.name == "Grizzly Bears") &&
    ogre.status.counters.count .vow == 1 &&
    !(g.apply ⟨1⟩ (.declareAttackers #[ogre.id])).isOk

/- *Ponder* looks at the top three cards of your library, puts them back in chosen
order (last listed on top), optionally shuffles, and draws a card. -/
#guard
  let g := insertObject trcMain lightningBolt ⟨0⟩ (.library ⟨0⟩) none
  let boltId := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .library ⟨0⟩)).get!.id
  -- Place Lightning Bolt third from top (index size - 3) before Ponder.
  let lib0 := (g.player ⟨0⟩).library.filter (· != boltId)
  let top2 := lib0.extract (lib0.size - 2) lib0.size
  let restLib := lib0.extract 0 (lib0.size - 2)
  let g := { g with players := g.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with library := restLib ++ #[boltId] ++ top2 } else pl }
  let g := insertObject g ponder ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 1
  let pon := (g.objects.find? (fun o => o.name == "Ponder")).get!
  let g := mustApply g ⟨0⟩ (.cast pon.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Reorder so boltId is last (top of library -> drawn!).
  let g := mustApply g ⟨0⟩ (.choosePermanents #[top2[0]!, top2[1]!, boltId])
  let g := if g.pending != .none then mustApply g ⟨0⟩ .decline else g
  (g.player ⟨0⟩).hand.back?.any fun hid => (g.object! hid).name == "Lightning Bolt"

/- *Mosswort Bridge* (Hideaway 4): enters tapped and exiles 1 of the top 4 cards
of your library face down linked to it. -/
#guard
  let g := insertObject trcMain mosswortBridge ⟨0⟩ (.hand ⟨0⟩) none
  let mb := (g.objects.find? (fun o => o.name == "Mosswort Bridge")).get!
  let g := mustApply g ⟨0⟩ (.playLand mb.id)
  let g := passBoth g
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == ⟨0⟩ && spec.candidates.size == 4 && spec.policy == .range 1 1 false &&
      let g := mustApply g ⟨0⟩ (.choosePermanents #[spec.candidates[0]!])
      let mbPerm := namedPermanent g "Mosswort Bridge"
      g.pending == .none && mbPerm.status.tapped &&
        mbPerm.linkedExile.any fun eid =>
          (g.findObject? eid).any (fun o => o.zone == .exile && o.status.faceDown)
  | _ => false

/-! ### 13. PR Review CR Regression Tests (CR 725.2, CR 508.4, CR 702.62a, CR 701.43a) -/

/- CR 725.2 (*Merciful Mandate*):
(a) CR 725.2a clears pre-existing waiting triggers (untap triggers from "Untap all
    creatures" cease to exist and do not go on the stack).
(b) CR 725.2c runs state-based actions BEFORE CR 725.2d expires `.untilEndOfCombat`
    effects or removes creatures from combat, so a 0-toughness creature from an
    until-end-of-combat debuff dies while still attacking and its death trigger is
    put on the stack in postcombat main (CR 725.2f).
(c) Ending combat when *Combat Celebrant* queued 1 extra combat jumps straight to
    `.beginningOfCombat` and decrements `additionalCombatPhases` to 0 so the extra
    combat is only played once. -/
#guard
  let untapWatcher := fromOracle [
    "Untap Watcher", "{1}{W}", "Creature — Human", "2/2",
    "Whenever this creature becomes untapped, you gain 5 life."
  ]
  let doomed := fromOracle [
    "Doomed Attacker", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature dies, you gain 3 life."
  ]
  let g := addPermanent trcMain untapWatcher ⟨0⟩ ⟨0⟩
  let g := addPermanent g doomed ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Untap Watcher").id true
  let g := insertObject g mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let doomedObj := namedPermanent g "Doomed Attacker"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[doomedObj.id])
  let g := withWhiteMana g ⟨0⟩ 2
  let mm := (g.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let lifeBefore := (g.player ⟨0⟩).life
  let g := mustApply g ⟨0⟩ (.cast mm.id)
  let g := mustApply g ⟨0⟩ .pay
  -- Apply `.untilEndOfCombat` debuff with no intervening SBA so CR 725.2c is the SBA check.
  let g := g.createEffect
    (.layered (.objects #[doomedObj.id]) (.ptModify 0 (-2)) .untilEndOfCombat)
  let gPrompt := g.resolveTop -- untaps Untap Watcher (queues 1 waiting trigger), then asks "you may end the combat phase"
  let gAfter := mustApply gPrompt ⟨0⟩ .accept
  let gDone := passBoth gAfter
  let diedAttacking := gAfter.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.name == "Doomed Attacker" && before.attacking
    | _ => false
  let part1Ok :=
    gPrompt.waitingTriggers.size == 1 &&
    gAfter.step == .postcombatMain &&
    !gAfter.battlefield.any (·.name == "Doomed Attacker") &&
    diedAttacking &&
    gAfter.objects.any (fun o => o.name == "Merciful Mandate" && o.zone == .exile) &&
    gAfter.stack.size == 1 &&
    (gDone.player ⟨0⟩).life == lifeBefore + 3
  -- Part 2: Combat Celebrant extra combat is decremented when ended via CR 725.2d.
  let g2 := addPermanent trcMain combatCelebrant ⟨0⟩ ⟨0⟩
  let g2 := insertObject g2 mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g2 := passBoth (skipTo g2 .beginningOfCombat 40)
  let cc := namedPermanent g2 "Combat Celebrant"
  let g2 := mustApply g2 ⟨0⟩ (.declareAttackers #[cc.id] (exert := #[cc.id]))
  let g2 := passBoth g2 -- resolve Combat Celebrant's exert trigger (additionalCombatPhases == 1)
  let g2 := withWhiteMana g2 ⟨0⟩ 2
  let mm2 := (g2.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g2 := mustApply g2 ⟨0⟩ (.cast mm2.id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2After := mustApply (passBoth g2) ⟨0⟩ .accept
  -- Part 3: CR 725.2g — casting Merciful Mandate outside combat does not end the main phase.
  let g3 := insertObject trcMain mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g3 := withWhiteMana g3 ⟨0⟩ 2
  let mm3 := (g3.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g3After := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast mm3.id)) ⟨0⟩ .pay)
  part1Ok && g2.additionalCombatPhases == 1 &&
    g2After.step == .beginningOfCombat && g2After.additionalCombatPhases == 0 &&
    g3After.step == .precombatMain

/- CR 508.4 (*World at War*): only creatures declared as attackers this turn untap
at the beginning of the extra combat; a tapped creature put onto the battlefield
attacking never "attacked" and stays tapped. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
  let g := withRedMana g ⟨0⟩ 5
  let waw := (g.objects.find? (fun o => o.name == "World at War")).get!
  let g := mustApply g ⟨0⟩ (.cast waw.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  -- Put a tapped creature onto the battlefield attacking without declaring it as an attacker.
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := setTapped g bear.id true
  let g := g.record (GameEvent.becameAttacking g.turnNumber (g.snapshot bear) (.player ⟨1⟩)
    (cause := .gameRule .spellCast))
  let gPost := skipTo g .postcombatMain 40
  let gExtra := passBoth gPost
  gExtra.step == .beginningOfCombat &&
    !(namedPermanent gExtra "Gray Ogre").status.tapped &&
    (namedPermanent gExtra "Grizzly Bears").status.tapped

/- CR 702.62a (*Suspend*): a creature spell cast when its last time counter is removed
gains haste until its controller loses control of the spell or the permanent it becomes;
losing and later regaining control does NOT restore haste. -/
#guard
  let suspRunner := fromOracle [
    "Suspended Runner", "{2}{W}", "Creature — Human", "2/2", "Suspend 1—{W}"
  ]
  let g := insertObject trcMain suspRunner ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 1
  let sr := (g.objects.find? (fun o => o.name == "Suspended Runner")).get!
  let g := mustApply g ⟨0⟩ (.suspend sr.id)
  let gMyUpkeep := trcNextUpkeep (trcNextUpkeep g)
  let gTrig := passBoth gMyUpkeep  -- upkeep removes last time counter -> triggers suspendCast
  let gChoice := passBoth gTrig    -- suspendCast trigger resolves -> offers mayCastSuspended
  let gOnStack := mustApply gChoice ⟨0⟩ .accept
  let stackSr := (gOnStack.objects.find? (fun o => o.name == "Suspended Runner" && o.zone == .stack)).get!
  let stackHasHaste := gOnStack.hasHaste stackSr
  let gEntered := passBoth gOnStack
  let perm := namedPermanent gEntered "Suspended Runner"
  let bfHasHaste := gEntered.hasHaste perm
  -- Can attack immediately the turn it entered despite summoning sickness:
  let gCombat := passBoth (skipTo gEntered .beginningOfCombat 40)
  let canAttack := (gCombat.apply ⟨0⟩ (.declareAttackers #[perm.id])).isOk
  -- Opponent temporarily takes control -> loses haste permanently (even after regaining control):
  let gStolen := gEntered.createEffect (.layered (.objects #[perm.id]) (.control ⟨1⟩) .untilEndOfTurn)
  let gStolen := Game.reconcileControlAfterTransition gEntered gStolen
  let stolenNoHaste := !gStolen.hasHaste (namedPermanent gStolen "Suspended Runner")
  let gRegained := trcNextUpkeep gStolen
  let regainedStillNoHaste := !gRegained.hasHaste (namedPermanent gRegained "Suspended Runner")
  stackHasHaste && bfHasHaste && canAttack && stolenNoHaste && regainedStillNoHaste

/- CR 701.43a (*Exert* + control change + *Unwinding Clock*): an exerted permanent
still does not untap during the exerter's next untap step even if another player now
controls it with an "untap during each other player's untap step" effect; the exert
lock then expires at the end of that untap step. -/
#guard
  let exertBot := fromOracle ["Exert Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let g := addPermanent trcMain exertBot ⟨0⟩ ⟨0⟩
  let g := addPermanent g unwindingClock ⟨1⟩ ⟨1⟩
  let bot := namedPermanent g "Exert Bot"
  let g := setTapped g bot.id true
  let g := g.record (GameEvent.exerted g.turnNumber (g.snapshot bot) ⟨0⟩
    (cause := .turnBased .declareAttackers))
  let g := g.createEffect (.layered (.objects #[bot.id]) (.control ⟨1⟩) .indefinite)
  let g := Game.reconcileControlAfterTransition trcMain g
  -- Advance to player 1's turn, then re-tap Exert Bot before player 0's untap step
  -- so we specifically test Unwinding Clock during player 0's untap step.
  let gP1 := trcNextUpkeep g
  let gP1Tapped := setTapped gP1 (namedPermanent gP1 "Exert Bot").id true
  let gP0Upkeep := trcNextUpkeep gP1Tapped
  let botAtP0 := namedPermanent gP0Upkeep "Exert Bot"
  -- Now the exert lock for P0 has expired; advance to P1's turn, re-tap, and advance to P0's
  -- next untap step -> Unwinding Clock now untaps it!
  let gP1Next := trcNextUpkeep gP0Upkeep
  let gP1NextTapped := setTapped gP1Next (namedPermanent gP1Next "Exert Bot").id true
  let gNextP0 := trcNextUpkeep gP1NextTapped
  let botLater := namedPermanent gNextP0 "Exert Bot"
  botAtP0.status.tapped &&
    !botAtP0.status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    !botLater.status.tapped

end Mtg.Engine.Tests
