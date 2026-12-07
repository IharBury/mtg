import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Special Guests (SPG) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Port Razer` (`2057–2058`)
- `Notion Thief` (`2060–2062`)
- `Expressive Iteration` (`2070–2072`)
- `Solitude`, `Subtlety`, `Fury` — Evoke (`2073–2079`)
- `Secluded Courtyard` (`2094`)
- `Expropriate` (`2096–2105`)
- `Maddening Hex` (`2116–2126`)
- `Sphinx's Tutelage` (`2136–2137`)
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
## 2057–2058 — `Port Razer`
-/

#guard (spgRuling 2057).comment.contains "combat"
#guard (spgRuling 2058).comment.contains "attack"

/- Rulings 2057–2058: Port Razer dealing combat damage to Player 1 untaps each
creature you control and creates an extra combat phase; in that extra combat
phase, Port Razer can't attack Player 1 again (already attacked Player 1 this turn). -/
#guard
  let g0 := addPermanent spgMain portRazer ⟨0⟩ ⟨0⟩
  let pr := namedPermanent g0 "Port Razer"
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gAtk1 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[pr.id] (some ⟨1⟩))
  let gBlk1 := skipToPending gAtk1 .declareBlockers 40
  let gBlk1 := mustApply gBlk1 ⟨1⟩ (.declareBlockers #[])
  -- Advance into the additional combat phase's declare attackers step
  let gAtk2 := skipToPending gBlk1 .declareAttackers 60
  let sameTurnExtraCombat := gAtk2.turnNumber == g0.turnNumber && gAtk2.activePlayer == ⟨0⟩
  let pr2 := namedPermanent gAtk2 "Port Razer"
  let untappedOk := !pr2.status.tapped
  let cantReattackP1 := !(gAtk2.apply ⟨0⟩ (.declareAttackers #[pr2.id] (some ⟨1⟩))).isOk
  sameTurnExtraCombat && untappedOk && cantReattackP1

/-!
## 2060–2062 — `Notion Thief`
-/

#guard (spgRuling 2060).comment.contains "draw"

/- Rulings 2060–2062: While Player 0 controls Notion Thief, an opponent's draw
outside the first draw of their draw step is redirected to Player 0 (Player 1
skips that draw and Player 0 draws instead); Player 1's first draw of their own
draw step is NOT redirected. -/
#guard
  let divination := fromOracle ["Divination Test", "{2}{U}", "Sorcery", "Draw two cards."]
  let g0 := addPermanent spgMain notionThief ⟨0⟩ ⟨0⟩
  let p0H0 := handSize g0 ⟨0⟩
  let p1H0 := handSize g0 ⟨1⟩
  -- Effect causes opponent (Player 1) to draw 2 cards during Player 0's turn -> Player 0 draws 2 instead!
  let g1 := g0.draw ⟨1⟩ 2
  let stolenDraws := handSize g1 ⟨0⟩ == p0H0 + 2 && handSize g1 ⟨1⟩ == p1H0
  -- Advance to Player 1's precombat main (through Player 1's draw step): Player 1 gets their 1 normal draw
  let gP1Main := skipTo (skipTo g0 .end 40) .precombatMain 60
  let normalDrawNotStolen := handSize gP1Main ⟨1⟩ == p1H0 + 1 && handSize gP1Main ⟨0⟩ == p0H0
  -- Now on Player 1's turn, Player 1 casts Divination (2 extra draws) -> both redirected to Player 0!
  let gP1Cast := addToHand (withBlueMana gP1Main ⟨1⟩ 4) divination ⟨1⟩
  let p0H1 := handSize gP1Cast ⟨0⟩
  let p1H1 := handSize gP1Cast ⟨1⟩
  let divCard := handCardNamed gP1Cast ⟨1⟩ "Divination Test"
  let g2 := Idle.settle (mustApply (mustApply gP1Cast ⟨1⟩ (.cast divCard.id)) ⟨1⟩ .pay) 20
  let extraDrawsStolen := handSize g2 ⟨0⟩ == p0H1 + 2 && handSize g2 ⟨1⟩ == p1H1 - 1
  stolenDraws && normalDrawNotStolen && extraDrawsStolen

/-!
## 2070–2072 — `Expressive Iteration`
-/

#guard (spgRuling 2070).comment.contains "play"
#guard (spgRuling 2072).comment.contains "two cards"

/- Rulings 2070–2072:
- With ≥3 cards in library: puts 1 into hand, 1 on bottom, and exiles 1 that you may play this turn.
- With only 2 cards in library: puts 1 into hand and 1 on bottom; none exiled.
- With only 1 card in library: puts 1 into hand; none bottomed or exiled. -/
#guard
  let g0 := addToHand (withBlueMana (withRedMana spgMain ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let ei := handCardNamed g0 ⟨0⟩ "Expressive Iteration"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ei.id)) ⟨0⟩ .pay)
  -- Pick Grizzly Bears for hand
  let bearId := (g1.player ⟨0⟩).library.back!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])
  -- Pick Mountain for bottom (Shock auto-exiles with play permission!)
  let mtnId := (g2.player ⟨0⟩).library.back!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[mtnId])) 20
  let exShock? := (g3.zoneObjects .exile).find? (·.name == "Shock")
  let threeCardOk := inHand g3 ⟨0⟩ "Grizzly Bears" &&
    (g3.player ⟨0⟩).library[0]?.any (fun id => (g3.findObject? id).any (·.name == "Mountain")) &&
    exShock?.any (fun o => !(g3.activePlayPermissions o).isEmpty)
  -- Test 2-card library: clear library to 2 cards -> 1 hand, 1 bottom, 0 exiled!
  let libClear (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g
  let gTwo0 := libClear spgMain ⟨0⟩
  let exBefore := (gTwo0.zoneObjects .exile).size
  let gTwo0 := addToLibraryTop (addToLibraryTop gTwo0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let gTwo0 := addToHand (withBlueMana (withRedMana gTwo0 ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let ei2 := handCardNamed gTwo0 ⟨0⟩ "Expressive Iteration"
  let gTwo1 := passBoth (mustApply (mustApply gTwo0 ⟨0⟩ (.cast ei2.id)) ⟨0⟩ .pay)
  let topId := (gTwo1.player ⟨0⟩).library.back!
  let gTwo2 := Idle.settle (mustApply gTwo1 ⟨0⟩ (.choosePermanents #[topId])) 20
  let twoCardOk := inHand gTwo2 ⟨0⟩ "Grizzly Bears" &&
    (gTwo2.player ⟨0⟩).library.size == 1 &&
    (gTwo2.zoneObjects .exile).size == exBefore
  threeCardOk && twoCardOk

/-!
## 2073–2079 — Evoke (`Solitude`, `Subtlety`, `Fury`)
-/

#guard (spgRuling 2073).comment.contains "evoke cost"

/- Rulings 2073–2079: Evoking Solitude by exiling a white card from hand pays
zero mana, exiles the white card, exiles an opponent's creature (giving them life
equal to its power), and sacrifices Solitude via its evoke ETB trigger; casting
Solitude normally for {3}{W}{W} keeps Solitude on the battlefield. -/
#guard
  let whiteCard := fromOracle ["White Filler", "{W}", "Creature — Human", "1/1"]
  let g0 := addPermanent (addToHand (addToHand spgMain solitude ⟨0⟩) whiteCard ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sol := handCardNamed g0 ⟨0⟩ "Solitude"
  let wf := handCardNamed g0 ⟨0⟩ "White Filler"
  let g1 := mustApply g0 ⟨0⟩ (.cast sol.id)
  let g1 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g1 := mustApply g1 ⟨0⟩ (.choosePermanents #[wf.id])
  let g2 := passBoth g1
  -- Both ETB triggers wait; settle (targeting Hill Giant or idle) -> Solitude is sacrificed
  let g3 := Idle.settle g2 30
  let evokeSacrificed := !onBattlefield g3 "Solitude" && inGraveyard g3 ⟨0⟩ "Solitude" &&
    (g3.zoneObjects .exile).any (·.name == "White Filler")
  -- Normal cast for {3}{W}{W} keeps Solitude on battlefield
  let gN0 := addToHand (withWhiteMana spgMain ⟨0⟩ 5) solitude ⟨0⟩
  let solN := handCardNamed gN0 ⟨0⟩ "Solitude"
  let gN1 := mustApply gN0 ⟨0⟩ (.cast solN.id)
  let gN2 := Idle.settle (mustApply gN1 ⟨0⟩ .pay) 30
  let normalStays := onBattlefield gN2 "Solitude"
  evokeSacrificed && normalStays

/-!
## 2094 — `Secluded Courtyard`
-/

#guard (spgRuling 2094).comment.contains "without a chosen type"

/- Ruling 2094: Secluded Courtyard chooses a creature type as it enters and taps
for mana of any color that can only be spent to cast a creature spell of the
chosen type or activate an ability of a creature or creature card of the chosen type. -/
#guard
  let g0 := addToHand spgMain secludedCourtyard ⟨0⟩
  let sc := handCardNamed g0 ⟨0⟩ "Secluded Courtyard"
  let g1 := mustApply g0 ⟨0⟩ (.playLand sc.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseName "Elf")
  let land := namedPermanent g2 "Secluded Courtyard"
  let choseElf := land.status.chosenCreatureType == some .elf
  -- Tap for {G} restricted to Elf -> can cast Llanowar Elves, CANNOT cast Giant Growth
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility land.id 1 #[.colored .green])
  let gElf := addToHand g3 llanowarElves ⟨0⟩
  let elf := handCardNamed gElf ⟨0⟩ "Llanowar Elves"
  let canCastElf := (gElf.apply ⟨0⟩ (.cast elf.id)).isOk
  let gNonElf := addToHand g3 giantGrowth ⟨0⟩
  let gg := handCardNamed gNonElf ⟨0⟩ "Giant Growth"
  let gNonElf := addPermanent gNonElf grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent gNonElf "Grizzly Bears"
  let gTry := mustApply (proposeTargeted gNonElf ⟨0⟩ gg.id (.permanent bear.id)) ⟨0⟩ .pay
  -- Restricted Elf mana cannot pay Giant Growth, so proposal reverses!
  let cantCastNonElf := !gTry.stack.any (fun e => (gTry.findObject? e.objectId).any (·.name == "Giant Growth"))
  choseElf && canCastElf && cantCastNonElf

/-!
## 2096–2105 — `Expropriate`
-/

#guard (spgRuling 2096).comment.contains "votes"

/- Rulings 2096–2105: Expropriate resolves Council's dilemma starting with
you: voting "time" (mode 0) grants an extra turn; voting "money" (mode 1) lets
you choose a permanent owned by that voter and gain control of it; Expropriate
exiles itself as it resolves. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 9) expropriate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let exp := handCardNamed g0 ⟨0⟩ "Expropriate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay)
  -- Player 0 votes time (mode 0), Player 1 votes money (mode 1)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 1)) 20
  let extraTurnQueued := g3.extraTurns.any (·.player == ⟨0⟩)
  let stoleGiant := (g3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant")
  let exiledSelf := (g3.zoneObjects .exile).any (·.name == "Expropriate") && !inGraveyard g3 ⟨0⟩ "Expropriate"
  extraTurnQueued && stoleGiant && exiledSelf

/-!
## 2116–2126 — `Maddening Hex`
-/

#guard (spgRuling 2116).comment.contains "stays attached"
#guard (spgRuling 2124).comment.contains "roll again"

private def runUntilHexD6Roll (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending == Pending.resolveRandom (.chooseIndex 6) then g
    else
      match g.apply g.priority .pass with
      | .ok g' => runUntilHexD6Roll g' n
      | .error _ => runUntilHexD6Roll (applyIdle g) n

/- Rulings 2116–2126: When enchanted player casts a noncreature spell, Maddening
Hex rolls a d6 (0-based index 4 -> result 5), deals 5 damage to that player, and
in a 2-player game (no other opponent) stays attached to them. -/
#guard
  let g0 := addPermanent spgMain maddeningHex ⟨0⟩ ⟨0⟩
  let hex := namedPermanent g0 "Maddening Hex"
  let g0 := g0.attachAuraToPlayer hex ⟨1⟩
  let g1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let g1 := addToHand (withRedMana g1 ⟨1⟩ 2) shock ⟨1⟩
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let p1Life0 := (g1.player ⟨1⟩).life
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.player ⟨0⟩)) ⟨1⟩ .pay
  -- Maddening Hex triggers on stack above Shock; resolve trigger up to d6 roll
  let gRoll := runUntilHexD6Roll g2 20
  -- Roll 5 (0-based index 4) -> 5 damage to Player 1, Maddening Hex stays attached to Player 1
  let g3 := Idle.settle (mustApply gRoll ⟨0⟩ (.supplyIndex 4)) 20
  let hexAfter := namedPermanent g3 "Maddening Hex"
  (g3.player ⟨1⟩).life == p1Life0 - 5 && hexAfter.attachedToPlayer == some ⟨1⟩

/-!
## 2136–2137 — `Sphinx's Tutelage`
-/

#guard (spgRuling 2136).comment.contains "Colorless is not a color"

/- Rulings 2136–2137: Whenever you draw a card, Sphinx's Tutelage makes target
opponent mill 2 cards; if both are nonland cards that share a color (two red
instants), it repeats until the milled pair does not meet that condition (e.g.
includes a land). -/
#guard
  let g0 := addPermanent spgMain sphinxsTutelage ⟨0⟩ ⟨0⟩
  -- Stack Player 1's library top (last pushed = top):
  -- Mill 1 (top 2): Shock (R) + Lightning Bolt (R) -> nonland + share red -> REPEAT!
  -- Mill 2 (next 2): Mountain (land) + Shock (R) -> includes land -> STOP!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) shock ⟨1⟩
  let gyBefore := (g0.player ⟨1⟩).graveyard.size
  let g1 := g0.draw ⟨0⟩ 1
  let g1 := g1.receivePriority ⟨0⟩
  -- Trigger waits for target opponent (Player 1)
  let g2 := Idle.settle g1 30
  (g2.player ⟨1⟩).graveyard.size == gyBefore + 4

end Mtg.Engine.SpgRulingTests
