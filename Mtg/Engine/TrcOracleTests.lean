import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.StarTrekCommanderFixtures

-- Merged from TrcOracleTests.lean
/-!
# Star Trek Commander (TRC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Commander* (TRC) is recorded in `uniqueOracleRulings`. Full TRC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TRC rulings live in `Mtg.Engine.TrcOracleTests2`
and `Mtg.Engine.Tests.StarTrekCommander`.
-/

namespace Mtg.Engine.TrcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueTrcOracleRulingCount == 467
#guard uniqueTrcOracleRulings.all (fun r => (trcRuling r.id).id == r.id)
#guard uniqueTrcOracleRulings.all (fun r => r.sets.any (· == "trc"))

end Mtg.Engine.TrcRulingTests.Part1

-- Merged from TrcOracleTests2.lean
/-
# Engine behavior for Star Trek Commander (TRC) judge rulings

These tests verify official Gatherer Oracle rulings on TRC cards against live
`Game` states. Each section tags its checks with the ruling id in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.TrcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def trcRulingMain : Game :=
  skipTo started .precombatMain 40

private def trcRulingNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1331–1333 — Alhammarret's Archive
-/

#guard (trcRuling 1331).comment.contains "your life total will actually become 17"
#guard (trcRuling 1332).comment.contains "multiplied by four"
#guard (trcRuling 1333).comment.contains "draw four times the number of cards"

/- Ruling 1331: setting life from 3 to 10 with *Alhammarret's Archive* causes you
to gain 7 × 2 = 14 life, bringing your life total to 17. -/
#guard
  let g := addPermanent trcRulingMain alhammarretsArchive ⟨0⟩ ⟨0⟩
  let g := g.setLife ⟨0⟩ 3 "drop to 3"
  let g := g.setLife ⟨0⟩ 10 "becomes 10"
  (g.player ⟨0⟩).life == 17

/- Rulings 1332 & 1333: two *Alhammarret's Archives* (ignoring legend rule)
quadruple life gain and quadruple extra draws. -/
#guard
  let g := addPermanent trcRulingMain alhammarretsArchive ⟨0⟩ ⟨0⟩
  let g := g.createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let g := addPermanent g alhammarretsArchive ⟨0⟩ ⟨0⟩
  let gLife := g.gainLife ⟨0⟩ 2
  let gDraw := g.draw ⟨0⟩ 2
  (gLife.player ⟨0⟩).life == 28 &&
    (gDraw.player ⟨0⟩).hand.size == (g.player ⟨0⟩).hand.size + 8

/-!
## 1380–1391 — Chronomantic Escape & Suspend
-/

#guard (trcRuling 1380).comment.contains "cast a creature with haste, that creature can't attack"
#guard (trcRuling 1381).comment.contains "can still attack a planeswalker you control"
#guard (trcRuling 1385).comment.contains "doesn't use the stack and can't be responded to"
#guard (trcRuling 1391).comment.contains "If you don't cast the card, it remains exiled"

/- Ruling 1380: a creature with haste entering AFTER *Chronomantic Escape* resolves
still cannot attack you until your next turn. Ruling 1381: it CAN still attack a
planeswalker you control. -/
#guard
  let pw := fromOracle ["Test Walker", "{2}{W}", "Legendary Planeswalker — Jace", "3", "+1: You gain 1 life."]
  let g := addPermanent trcRulingMain pw ⟨0⟩ ⟨0⟩
  let g := g.addCounters (namedPermanent g "Test Walker") .loyalty 3
  let g := insertObject g chronomanticEscape ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 6
  let ce := (g.objects.find? (fun o => o.name == "Chronomantic Escape")).get!
  let g := mustApply g ⟨0⟩ (.cast ce.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := skipTo (trcRulingNextUpkeep g) .precombatMain 40
  let g := addPermanent g ragingGoblin ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let gob := namedPermanent g "Raging Goblin"
  let walker := namedPermanent g "Test Walker"
  !(g.apply ⟨1⟩ (.declareAttackers #[gob.id])).isOk &&
    (g.apply ⟨1⟩ (.declareAttackers #[gob.id] (planeswalkers := #[some walker.id]))).isOk

/- Ruling 1391: declining to cast a suspended card when the last time counter is
removed leaves it exiled with no time counters. -/
#guard
  let g := insertObject trcRulingMain chronomanticEscape ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let ce := (g.objects.find? (fun o => o.name == "Chronomantic Escape")).get!
  let g := mustApply g ⟨0⟩ (.suspend ce.id)
  let ceEx := (g.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).get!
  let g := g.recordRemoveCounters ceEx.id .time 2
  let g := trcRulingNextUpkeep (trcRulingNextUpkeep g)
  let g := passBoth (passBoth g)
  let g := mustApply g ⟨0⟩ .decline
  (g.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).any (·.status.time == 0)

/-!
## 1411, 1413, 1414, 1417 — Combat Celebrant & Exert
-/

#guard (trcRuling 1411).comment.contains "untaps all of your creatures, not just the ones that are attacking"
#guard (trcRuling 1413).comment.contains "no main phase between your combat phases"
#guard (trcRuling 1414).comment.contains "even if Combat Celebrant doesn't survive"
#guard (trcRuling 1417).comment.contains "already untapped during your next untap step"

/- Ruling 1414 & 1417: exerting *Combat Celebrant* still grants the extra combat
even if it dies during the first combat; if an exerted creature is already untapped
at its next untap step, exert expires without carrying over to a later untap step. -/
#guard
  let g := trcCombatCelebrantFlow.1
  let cc := namedPermanent g "Combat Celebrant"
  let deadExtraOk :=
    let gDead := (g.move cc.id (.graveyard ⟨0⟩) none (verb := some .destroy)).1
    (passBoth (skipTo gDead .endOfCombat 40)).step == .beginningOfCombat
  let untapClearOk :=
    let gUntapped := setTapped g cc.id false
    let gMyNextUpkeep := trcRulingNextUpkeep (trcRulingNextUpkeep gUntapped)
    let ccNow := namedPermanent gMyNextUpkeep "Combat Celebrant"
    let gRetapped := setTapped gMyNextUpkeep ccNow.id true
    let gTwoTurnsLater := trcRulingNextUpkeep (trcRulingNextUpkeep gRetapped)
    !(namedPermanent gTwoTurnsLater "Combat Celebrant").status.tapped
  deadExtraOk && untapClearOk

/-!
## 1433 — Concerted Effort
-/

#guard (trcRuling 1433).comment.contains "even if Concerted Effort or the original creature"

/- Ruling 1433: creatures keep keywords shared by *Concerted Effort* until end of
turn even after Concerted Effort leaves the battlefield. -/
#guard
  let g := addPermanent trcRulingMain concertedEffort ⟨0⟩ ⟨0⟩
  let g := addPermanent g imperialHullbreachers ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := passBoth (trcRulingNextUpkeep (trcRulingNextUpkeep g))
  let ce := namedPermanent g "Concerted Effort"
  let g := (g.move ce.id (.graveyard ⟨0⟩) none (verb := some .destroy)).1
  g.hasFlying (namedPermanent g "Gray Ogre")

/-!
## 1470, 1488, 1534, 1536 — Everflowing Chalice, Forsaken Monument, Hugh, Hullbreachers
-/

#guard (trcRuling 1470).comment.contains "without kicking it at all"
#guard (trcRuling 1488).comment.contains "more than one {C}, you add only one additional {C}"
#guard (trcRuling 1534).comment.contains "Countering a spell with replicate won't affect the copies"
#guard (trcRuling 1536).comment.contains "spell is countered, the squad ability will not trigger"

/- Ruling 1470: casting *Everflowing Chalice* with 0 multikicker enters with 0
charge counters and produces 0 mana. -/
#guard
  let g := insertObject trcRulingMain everflowingChalice ⟨0⟩ (.hand ⟨0⟩) none
  let ch := (g.objects.find? (fun o => o.name == "Everflowing Chalice")).get!
  let g := mustApply g ⟨0⟩ (.cast ch.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := passBoth g
  let chPerm := namedPermanent g "Everflowing Chalice"
  let g := mustApply g ⟨0⟩ (.activateManaAbility chPerm.id 0 #[])
  chPerm.status.charge == 0 && (g.player ⟨0⟩).manaPool.get .colorless == 0

/- Ruling 1488: tapping an artifact that produces 2 `{C}` while controlling
*Forsaken Monument* adds only 1 additional `{C}` (total 3 `{C}`, not 4). -/
#guard
  let g := addPermanent trcRulingMain forsakenMonument ⟨0⟩ ⟨0⟩
  let g := addPermanent g everflowingChalice ⟨0⟩ ⟨0⟩
  let ch := namedPermanent g "Everflowing Chalice"
  let g := g.addCounters ch .charge 2
  let g := mustApply g ⟨0⟩ (.activateManaAbility ch.id 0 #[.colorless, .colorless])
  (g.player ⟨0⟩).manaPool.get .colorless == 3

/-!
## 1508, 1509 — Battlefront (`Own the Day`)
-/

#guard (trcRuling 1508).comment.contains "left the game later in the turn are still counted"
#guard (trcRuling 1509).comment.contains "won't count an opponent if you attacked only planeswalkers"

/- Ruling 1509: attacking only an opponent's planeswalker does NOT reduce the cost
of *Own the Day* (still costs `{4}{R}{R}` = 6, so 5 red mana is insufficient). -/
#guard
  let pw := fromOracle ["Test Walker", "{2}{W}", "Legendary Planeswalker — Jace", "3", "+1: You gain 1 life."]
  let g := addPermanent trcRulingMain grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g pw ⟨1⟩ ⟨1⟩
  let g := g.addCounters (namedPermanent g "Test Walker") .loyalty 3
  let g := insertObject g ownTheDay ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let walker := namedPermanent g "Test Walker"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id] (planeswalkers := #[some walker.id]))
  let g := withRedMana (skipTo g .postcombatMain 40) ⟨0⟩ 5
  let otd := (g.objects.find? (fun o => o.name == "Own the Day")).get!
  let g := mustApply g ⟨0⟩ (.cast otd.id)
  let g := mustApply g ⟨0⟩ .pay
  g.opponentsAttackedThisTurn ⟨0⟩ == 0 && g.stack.isEmpty &&
    g.objects.any (fun o => o.name == "Own the Day" && o.zone == .hand ⟨0⟩)

/-!
## 1581–1583 — Pavel Chekov, First Posting
-/

#guard (trcRuling 1582).comment.contains "If no card of the chosen type is found"
#guard (trcRuling 1583).comment.contains "If your library is empty, you can still choose to replace"

/- Ruling 1583: with an empty library, replacing a draw with *Pavel Chekov, First
Posting* avoids drawing from an empty library so you do NOT lose the game! -/
#guard
  let g := addPermanent trcRulingMain pavelChekovFirstPosting ⟨0⟩ ⟨0⟩
  let g : Game := { g with players := g.players.map fun (pl : Player) => if pl.id == ⟨0⟩ then { pl with library := #[] } else pl }
  let g := g.draw ⟨0⟩ 1
  let g :=
    match g.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun (c : ReplacementId) => c.kind == .replaceDrawWithRevealUntil)).getD cs[0]!
      mustApply g p (.chooseReplacement pick)
    | _ => g
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := g.checkSBA
  !g.over && g.stillInGame ⟨0⟩

/-!
## 1587, 1589, 1590, 1594, 1598 — Ponder, Port Town, Promise of Loyalty, Qo'noS Quartermaster
-/

#guard (trcRuling 1587).comment.contains "includes the three cards you just looked at"
#guard (trcRuling 1589).comment.contains "doesn't have to be a basic land"
#guard (trcRuling 1590).comment.contains "Port Town itself is neither a Plains nor an Island"
#guard (trcRuling 1594).comment.contains "vow counter is removed from the creature, it can attack as normal"
#guard (trcRuling 1598).comment.contains "triggered ability isn't a mana ability"

/- Ruling 1590: another *Port Town* in hand has neither Plains nor Island subtype,
so it cannot be revealed to let Port Town enter untapped. -/
#guard
  let g := insertObject trcRulingMain portTown ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g portTown ⟨0⟩ (.hand ⟨0⟩) none
  let pt := (g.objects.find? (fun o => o.name == "Port Town")).get!
  let g := mustApply g ⟨0⟩ (.playLand pt.id)
  g.pending == .none && (namedPermanent g "Port Town").status.tapped

/- Ruling 1594: removing the vow counter from the creature chosen by *Promise of
Loyalty* lets it attack you again. -/
#guard
  let g := trcPromiseOfLoyalty
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.recordRemoveCounters ogre.id .vow 1
  (g.apply ⟨1⟩ (.declareAttackers #[ogre.id])).isOk

/-!
## 1618, 1653, 1666–1668, 1678–1680, 1683–1693 — Return to Dust, Best of Both Worlds, Tuvok, Unwinding Clock, World at War
-/

#guard (trcRuling 1618).comment.contains "always target a second artifact or enchantment"
#guard (trcRuling 1653).comment.contains "even if it's no longer a Borg"
#guard (trcRuling 1666).comment.contains "ignores all requirements, restrictions, and costs"
#guard (trcRuling 1667).comment.contains "doesn't cause \"whenever this creature attacks\" abilities to trigger"
#guard (trcRuling 1679).comment.contains "stop the artifact from untapping during another player's untap step"
#guard (trcRuling 1683).comment.contains "doesn't resolve for any reason"
#guard (trcRuling 1689).comment.contains "remains exiled for the rest of the game"
#guard (trcRuling 1691).comment.contains "cast during that third main phase, no additional phases are created"
#guard (trcRuling 1693).comment.contains "untap when the new combat phase created by the spell begins"

/- Ruling 1679: *Unwinding Clock* still untaps an artifact during an opponent's
untap step even if that artifact has "doesn't untap during its controller's untap step". -/
#guard
  let lockedRock := fromOracle ["Locked Artifact", "{1}", "Artifact", "This artifact doesn't untap during your untap step."]
  let g := addPermanent trcRulingMain unwindingClock ⟨0⟩ ⟨0⟩
  let g := addPermanent g lockedRock ⟨0⟩ ⟨0⟩
  let rock := namedPermanent g "Locked Artifact"
  let g := setTapped g rock.id true
  let gOpp := trcRulingNextUpkeep g
  !(namedPermanent gOpp "Locked Artifact").status.tapped

/- Ruling 1689: declining to cast a spell with rebound from exile during your upkeep
leaves it exiled permanently and does not re-trigger on a subsequent upkeep. -/
#guard
  let g := trcWorldAtWarFlow.2.2.2
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .decline
  let gLater := trcRulingNextUpkeep (trcRulingNextUpkeep g)
  gLater.stack.isEmpty &&
    gLater.objects.any (fun o => o.name == "World at War" && o.zone == .exile)

/- Rulings 1666 & 1667 (*Tuvok, Chief Tactical Officer*): flashing Tuvok in during
the declare attackers step reselects which player/permanent an attacking creature is
attacking without re-triggering attack triggers. -/
#guard
  let pw := fromOracle ["Test Walker", "{2}{W}", "Legendary Planeswalker — Jace", "3", "+1: You gain 1 life."]
  let g := addPermanent trcRulingMain ferociousColonist ⟨1⟩ ⟨1⟩
  let g := addPermanent g pw ⟨0⟩ ⟨0⟩
  let g := g.addCounters (namedPermanent g "Test Walker") .loyalty 3
  let g := trcRulingNextUpkeep g
  let g := insertObject g tuvokChiefTacticalOfficer ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let fc := namedPermanent g "Ferocious Colonist"
  let g := mustApply g ⟨1⟩ (.declareAttackers #[fc.id])
  let g := passBoth g
  let g := withBlueMana (mustApply g ⟨1⟩ .pass) ⟨0⟩ 3
  let tuv := (g.objects.find? (fun o => o.name == "Tuvok, Chief Tactical Officer")).get!
  let g := mustApply g ⟨0⟩ (.cast tuv.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let fcNow := namedPermanent g "Ferocious Colonist"
  let g := mustApply g ⟨0⟩ (.target (.permanent fcNow.id))
  let g := passBoth g
  let walker := namedPermanent g "Test Walker"
  let g := mustApply g ⟨0⟩ (.choosePermanents #[walker.id])
  let fcAfter := namedPermanent g "Ferocious Colonist"
  fcAfter.status.attackingTarget == some (.planeswalker walker.id) &&
    g.power fcAfter == 1

end Mtg.Engine.TrcRulingTests.Part2
