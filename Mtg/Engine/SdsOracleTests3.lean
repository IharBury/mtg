import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Mogis, God of Slaughter` through `Torbran, Thane of Red Fell`), tagged with
their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sdsMain : Game :=
  skipTo started .precombatMain 40

private def sdsNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1731–1744 — Mogis, God of Slaughter
-/

#guard (sdsRuling 1731).comment.contains "Numeric mana symbols"
#guard (sdsRuling 1732).comment.contains "Mana symbols in the text boxes"
#guard (sdsRuling 1733).comment.contains "Hybrid mana symbols, monocolored hybrid mana symbols, and Phyrexian mana symbols"
#guard (sdsRuling 1734).comment.contains "as the ability resolves"
#guard (sdsRuling 1735).comment.contains "can't sacrifice a creature"
#guard (sdsRuling 1736).comment.contains "hybrid symbol that is both of those colors is counted just once"
#guard (sdsRuling 1737).comment.contains "always a creature card in other zones"
#guard (sdsRuling 1738).comment.contains "mana symbols in its mana cost won't be counted"
#guard (sdsRuling 1739).comment.contains "including the mana symbols in the mana cost of the God itself"
#guard (sdsRuling 1740).comment.contains "loses the type creature and the creature type God"
#guard (sdsRuling 1741).comment.contains "regardless of whether they're creatures"
#guard (sdsRuling 1742).comment.contains "removed from combat. It won't rejoin combat"
#guard (sdsRuling 1743).comment.contains "Counters put on a God remain on it while it's not a creature"
#guard (sdsRuling 1744).comment.contains "lose all abilities, its ability that causes it to stop being a creature still applies"

/- Rulings 1731, 1732, 1733, 1736, 1737, 1740, 1743, 1744:
Devotion to black and red ignores numeric symbols and text-box symbols, counts
hybrid `{B/R}` ONCE, counts Phyrexian `{B/P}`, keeps Mogis a creature card in
hand/graveyard/stack, strips Creature + God when devotion < 7, retains counters
when not a creature, and still makes Mogis non-creature even if a Layer 6 effect
causes Mogis to lose all abilities. -/
#guard
  let brHybrid := fromOracle ["Rakdos Hybrid", "{B/R}{B/R}", "Enchantment"]
  let phyBlack := fromOracle ["Phyrexian Charm", "{B/P}{B/P}", "Artifact"]
  let textOnly := fromOracle ["Text Box Red", "{5}", "Artifact", "{R}{R}{R}: Add {R}."]
  let loseAll := fromOracle ["Humility Blanket", "{3}{W}", "Enchantment", "Creatures lose all abilities."]
  let g0 := addToHand sdsMain mogisGodOfSlaughter ⟨0⟩
  -- 1737: always a creature card in hand regardless of devotion (0).
  let handIsCreature := g0.isCreature (handCardNamed g0 ⟨0⟩ "Mogis, God of Slaughter")
  -- On battlefield alone: devotion = 2 ({B}{R} from Mogis, numeric {2} ignored) < 7 -> NOT a creature, NOT a God!
  let g1 := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 textOnly ⟨0⟩ ⟨0⟩ -- {5} and text-box {R}{R}{R} don't count!
  let m1 := namedPermanent g1 "Mogis, God of Slaughter"
  let lowDevOk := !g1.isCreature m1 && !g1.hasSubtype m1 .god &&
    g1.hasType m1 .enchantment && g1.hasSupertype m1 .legendary
  -- Add Rakdos Hybrid ({B/R}{B/R} = +2, NOT +4!) and Phyrexian Charm ({B/P}{B/P} = +2) -> 2+2+2 = 6 < 7!
  let g6 := addPermanent (addPermanent g1 brHybrid ⟨0⟩ ⟨0⟩) phyBlack ⟨0⟩ ⟨0⟩
  let dev6NotCreature := !g6.isCreature (namedPermanent g6 "Mogis, God of Slaughter")
  -- Add one more {R} permanent -> devotion = 7 -> IS a creature and IS a God!
  let g7 := addPermanent g6 ragingGoblin ⟨0⟩ ⟨0⟩
  let m7 := namedPermanent g7 "Mogis, God of Slaughter"
  let dev7IsCreature := g7.isCreature m7 && g7.hasSubtype m7 .god
  -- 1743: +1/+1 counter placed on Mogis remains when devotion drops below 7.
  let gCtr := g7.addCounters m7 .plusOnePlusOne 2
  let gCtr := gCtr.destroyPermanent (namedPermanent gCtr "Raging Goblin")
  let ctrOk := !gCtr.isCreature (namedPermanent gCtr "Mogis, God of Slaughter") &&
    (namedPermanent gCtr "Mogis, God of Slaughter").status.plusOnePlusOne == 2
  -- 1744: losing all abilities in Layer 6 still leaves Mogis a non-creature in Layer 4 when devotion < 7!
  let gLose := addPermanent g1 loseAll ⟨1⟩ ⟨1⟩
  let loseAllOk := !gLose.isCreature (namedPermanent gLose "Mogis, God of Slaughter")
  handIsCreature && lowDevOk && dev6NotCreature && dev7IsCreature && ctrOk && loseAllOk

/- Rulings 1738 & 1739: with devotion 5 on board BEFORE Mogis enters:
- During ETB replacement (CR 614.12), Mogis's own `{B}{R}` is NOT counted (5 < 7),
  so "Other creatures you control enter with an additional +1/+1 counter on them."
  does NOT give Mogis a +1/+1 counter!
- After Mogis enters, Mogis's `{B}{R}` IS counted (5 + 2 = 7), so "Whenever a
  creature enters" DOES trigger! -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  let creaturesBonus := fromOracle ["ETB Counter Test", "{1}{W}", "Enchantment", "Other creatures you control enter with an additional +1/+1 counter on them."]
  let etbTrig := fromOracle ["Soul Sister Test", "{W}", "Enchantment", "Whenever a creature enters, you gain 1 life."]
  let g := addPermanent sdsMain devotion5 ⟨0⟩ ⟨0⟩
  let g := addPermanent g creaturesBonus ⟨0⟩ ⟨0⟩
  let g := addPermanent g etbTrig ⟨0⟩ ⟨0⟩
  let g := addToHand g mogisGodOfSlaughter ⟨0⟩
  let g := withBlackMana (withRedMana g ⟨0⟩ 3) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mogis, God of Slaughter").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let mogis := namedPermanent g "Mogis, God of Slaughter"
  g.isCreature mogis && mogis.status.plusOnePlusOne == 0 && (g.player ⟨0⟩).life == 21

/- Rulings 1735, 1741, 1742:
- Upkeep trigger still functions when Mogis is not a creature (1741) and deals 2
  damage if opponent controls no creatures to sacrifice (1735).
- If Mogis is attacking and stops being a creature mid-combat, it is removed
  from combat (CR 506.4) and stays out of combat even if devotion returns to 7 (1742). -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  -- 1735 & 1741: non-creature Mogis deals 2 damage on opponent's upkeep when opponent has no creatures.
  let gUpk := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let gUpk := passBoth (sdsNextUpkeep gUpk)
  let upkeepDmgOk := (gUpk.player ⟨1⟩).life == 18
  -- 1742: attacking Mogis loses devotion mid-combat -> removed from combat and doesn't rejoin.
  let gCmb := addPermanent (addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩) devotion5 ⟨0⟩ ⟨0⟩
  let gCmb := passBoth (skipTo gCmb .beginningOfCombat 40)
  let gCmb := mustApply gCmb ⟨0⟩ (.declareAttackers #[(namedPermanent gCmb "Mogis, God of Slaughter").id])
  let wasAtk := (namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := gCmb.destroyPermanent (namedPermanent gCmb "Five Red")
  let removedOk := !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := addPermanent gCmb devotion5 ⟨0⟩ ⟨0⟩
  let staysRemoved := gCmb.isCreature (namedPermanent gCmb "Mogis, God of Slaughter") &&
    !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  upkeepDmgOk && wasAtk && removedOk && staysRemoved

/-!
## 1745–1746 — Prosper, Tome-Bound
-/

#guard (sdsRuling 1745).comment.contains "pay all costs and follow all timing rules"
#guard (sdsRuling 1746).comment.contains "triggers whenever you play any cards from exile"

/- Rulings 1745 & 1746: Prosper's Mystic Arcanum exiles top card at end step
playable until end of your next turn (paying normal costs/timing); Pact Boon
triggers to create a Treasure whenever you play ANY card from exile (including
lands or cards exiled by another effect). -/
#guard
  let g := addPermanent sdsMain prosperTomeBound ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g ragingGoblin ⟨0⟩
  let g := passBoth (skipTo g .end 40)
  -- Raging Goblin is exiled at end step; advance to our next precombat main.
  let g := skipTo (sdsNextUpkeep (sdsNextUpkeep g)) .precombatMain 40
  let gobEx := (g.objects.find? (fun o => o.name == "Raging Goblin" && o.zone == .exile)).get!
  -- Cannot cast without paying mana (Ruling 1745: paying with empty pool reverses the cast).
  let gUnpaid := mustApply (mustApply g ⟨0⟩ (.cast gobEx.id)) ⟨0⟩ .pay
  let cantFree := gUnpaid.stack.isEmpty && !onBattlefield gUnpaid "Raging Goblin" &&
    gUnpaid.objects.any (fun o => o.name == "Raging Goblin" && o.zone == .exile)
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast gobEx.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let treasureCount := (g.permanentsOf ⟨0⟩).filter (fun o => g.hasSubtype o .treasure) |>.size
  cantFree && onBattlefield g "Raging Goblin" && treasureCount == 1

/-!
## 1747–1751 — Riku of Many Paths
-/

#guard (sdsRuling 1747).comment.contains "spell is modal if it has two or more options in a bulleted list"
#guard (sdsRuling 1748).comment.contains "Khans of Tarkir"
#guard (sdsRuling 1749).comment.contains "number of times you chose a mode for the modal spell you cast"
#guard (sdsRuling 1750).comment.contains "can't choose the same mode of Riku's triggered ability more than once"
#guard (sdsRuling 1751).comment.contains "pay all costs and follow all normal timing rules for cards played from exile"

/- Rulings 1747, 1749, 1750: casting a modal spell (Hull Breach, 1 mode chosen)
triggers Riku with X = 1; casting a non-modal spell (Shock) does NOT trigger
Riku; casting a modal spell with 2 modes chosen triggers Riku with X = 2 and
forbids picking the same Riku mode twice. -/
#guard
  let twoModeSpell := fromOracle [
    "Twin Choice", "{1}{U}", "Instant",
    "Choose two —",
    "• You gain 1 life.",
    "• You gain 2 life."
  ]
  let g0 := addPermanent sdsMain rikuOfManyPaths ⟨0⟩ ⟨0⟩
  -- Non-modal spell (Shock) does NOT trigger Riku.
  let gNonModal := addToHand (withRedMana g0 ⟨0⟩ 1) shock ⟨0⟩
  let gNonModal := mustApply gNonModal ⟨0⟩ (.cast (handCardNamed gNonModal ⟨0⟩ "Shock").id)
  let gNonModal := mustApply gNonModal ⟨0⟩ (.target (.player ⟨1⟩))
  let gNonModal := mustApply gNonModal ⟨0⟩ .pay
  let nonModalOk := gNonModal.stack.size == 1
  -- Modal spell with 2 modes chosen -> Riku allows up to 2 distinct modes (mode 1: +1/+1 & trample, mode 2: 1/1 Bird).
  let gMod := addToHand (withBlueMana g0 ⟨0⟩ 2) twoModeSpell ⟨0⟩
  let gMod := mustApply gMod ⟨0⟩ (.cast (handCardNamed gMod ⟨0⟩ "Twin Choice").id)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 0)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let gMod := mustApply gMod ⟨0⟩ .pay
  -- Riku trigger asks for modes (up to 2): pick mode 1 (+1/+1 & trample), reject repeating mode 1 (1750), pick mode 2 (Bird).
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let rejectDup := !(gMod.apply ⟨0⟩ (.chooseMode 1)).isOk
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 2)
  let gMod := Idle.settle gMod 20
  let riku := namedPermanent gMod "Riku of Many Paths"
  let birdOk := (gMod.permanentsOf ⟨0⟩).any (fun o => gMod.hasSubtype o .bird && gMod.hasFlying o)
  nonModalOk && rejectDup && riku.status.plusOnePlusOne == 1 && gMod.hasTrample riku && birdOk

/-!
## 1752–1754 — Rishkar, Peema Renegade
-/

#guard (sdsRuling 1752).comment.contains "Rishkar can be a target of its own triggered ability"
#guard (sdsRuling 1753).comment.contains "can't target the same creature twice"
#guard (sdsRuling 1754).comment.contains "any kind of counter on it"

/- Rulings 1752, 1753, 1754: Rishkar can target itself with its ETB (not twice),
and ANY counter (e.g. a shield counter, not just +1/+1) grants `{T}: Add {G}`. -/
#guard
  let g := addPermanent sdsMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.addCounters (namedPermanent g "Grizzly Bears") .shield 1
  let g := addToHand (withGreenMana g ⟨0⟩ 3) rishkarPeemaRenegade ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Rishkar, Peema Renegade").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let rish := namedPermanent g "Rishkar, Peema Renegade"
  -- 1753: cannot target Rishkar twice.
  let noDup := !(g.apply ⟨0⟩ (.targets #[.permanent rish.id, .permanent rish.id])).isOk
  -- 1752: Rishkar targets itself.
  let g := mustApply g ⟨0⟩ (.target (.permanent rish.id))
  let g := passBoth g
  -- 1754: Grizzly Bears (which only has a shield counter, no +1/+1) can tap for {G}!
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.tapForMana bears.id (.colored .green))
  noDup && (namedPermanent g "Rishkar, Peema Renegade").status.plusOnePlusOne == 1 &&
    (g.player ⟨0⟩).manaPool.green == 1

/-!
## 1755–1760 — Sen Triplets
-/

#guard (sdsRuling 1755).comment.contains "can't activate any abilities, including mana abilities"
#guard (sdsRuling 1756).comment.contains "Activated abilities are written in the form"
#guard (sdsRuling 1757).comment.contains "Triggered abilities are unaffected by Sen Triplets"
#guard (sdsRuling 1758).comment.contains "replacement effects"
#guard (sdsRuling 1759).comment.contains "can't activate abilities of cards in the target opponent's hand"
#guard (sdsRuling 1760).comment.contains "doesn't allow you to play more than one land during your turn"

/- Rulings 1755, 1757, 1759, 1760: Sen Triplets' upkeep trigger locks target
opponent from casting spells or activating ANY abilities (including mana
abilities!), reveals their hand, lets you play lands (still max 1/turn) and cast
spells from their hand, does NOT let you activate hand abilities of cards in
their hand, and leaves their triggered abilities unaffected. -/
#guard
  let g := addPermanent sdsMain senTriplets ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := emptyHand g ⟨1⟩
  let g := addToHand (addToHand (addToHand g plains ⟨1⟩) ragingGoblin ⟨1⟩) talonGatesOfMadara ⟨1⟩
  -- Advance to our next upkeep (skip opponent's turn, then our upkeep).
  let g := sdsNextUpkeep (sdsNextUpkeep g)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  -- Opponent's hand is revealed, opponent cannot cast spells or activate abilities (even tapping Forest for mana!).
  let rulesOk := g.handRevealedThisTurn ⟨1⟩ && g.cantCastSpellsThisTurn ⟨1⟩ &&
    g.cantActivateAbilitiesThisTurn ⟨1⟩ && g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ true &&
    g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ false
  let oppCantMana := !(g.apply ⟨1⟩ (.tapForMana (namedPermanent g "Forest").id (.colored .green))).isOk
  -- Advance to precombat main: player 0 plays Plains from opponent's hand, cannot play a second land (1760),
  -- casts Raging Goblin from opponent's hand, and cannot activate Talon Gates in opponent's hand (1759).
  let g := skipTo g .precombatMain 40
  let oppPlains := handCardNamed g ⟨1⟩ "Plains"
  let oppGob := handCardNamed g ⟨1⟩ "Raging Goblin"
  let oppTalon := handCardNamed g ⟨1⟩ "Talon Gates of Madara"
  let g := mustApply g ⟨0⟩ (.playLand oppPlains.id)
  let g := addToHand g forest ⟨0⟩
  let noExtraLand := !(g.apply ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)).isOk
  let g := withRedMana g ⟨0⟩ 5
  let noOppHandAct := !(g.apply ⟨0⟩ (.activate oppTalon.id 2)).isOk
  let g := mustApply g ⟨0⟩ (.cast oppGob.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  rulesOk && oppCantMana && noExtraLand && noOppHandAct &&
    onBattlefield g "Plains" && g.controllerOf (namedPermanent g "Plains") == some ⟨0⟩ &&
    onBattlefield g "Raging Goblin" && g.controllerOf (namedPermanent g "Raging Goblin") == some ⟨0⟩

/-!
## 1761 — Sheoldred, the Apocalypse
-/

#guard (sdsRuling 1761).comment.contains "choose the order that the triggered abilities will resolve in"

/- Ruling 1761: when both you and an opponent draw a card simultaneously,
Sheoldred's two triggers both belong to you, so you choose their order (and get
+2 life while opponent loses 2 life). -/
#guard
  let g := addPermanent sdsMain sheoldredTheApocalypse ⟨0⟩ ⟨0⟩
  let g := g.withBatch none (fun g => (g.draw ⟨0⟩ 1).draw ⟨1⟩ 1)
  let g := g.receivePriority ⟨0⟩
  let orderPrompt := g.pending == .chooseTriggerToStack ⟨0⟩ && g.waitingTriggers.size == 2
  let g := Idle.settle g 20
  orderPrompt && (g.player ⟨0⟩).life == 22 && (g.player ⟨1⟩).life == 18

/-!
## 1762–1763 — Sisay, Weatherlight Captain
-/

#guard (sdsRuling 1762).comment.contains "last known existence on the battlefield"
#guard (sdsRuling 1763).comment.contains "X is considered to be 0"

/- Rulings 1762 & 1763: Sisay gets +1/+1 for each color among other legendary
permanents you control; if Sisay leaves the battlefield before her search
ability resolves, it uses her last-known power; and `{X}` counts as 0 (so
Mikaeus `{X}{W}` has MV 1 < Sisay's power 2). -/
#guard
  -- 1762: Sisay (2/2) + Mogis (B/R -> +2/+2 -> 4/4) -> activate {W}{U}{B}{R}{G}, destroy Sisay before resolve -> LKI power 4 finds MV 3 (Loot)!
  let g := addPermanent (addPermanent sdsMain sisayWeatherlightCaptain ⟨0⟩ ⟨0⟩) mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let sisayBoosted := g.power (namedPermanent g "Sisay, Weatherlight Captain") == 4
  let g := addToLibraryTop (addToLibraryTop g lootExuberantExplorer ⟨0⟩) mikaeusTheLunarch ⟨0⟩
  let g := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Sisay, Weatherlight Captain").id 0)
  let g := mustApply g ⟨0⟩ .pay
  -- Destroy Sisay while ability is on the stack!
  let g := g.destroyPermanent (namedPermanent g "Sisay, Weatherlight Captain")
  let g := passBoth g
  -- Both Loot (MV 3 < LKI power 4) and Mikaeus ({X}{W} -> MV 1 < 4) are legal choices!
  -- (Mikaeus enters with X=0 as a 0/0 and immediately goes to the graveyard via SBA.)
  let lootCard := (g.objects.find? (fun o => o.name == "Loot, Exuberant Explorer")).get!
  let mikCard := (g.objects.find? (fun o => o.name == "Mikaeus, the Lunarch")).get!
  let gLoot := mustApply g ⟨0⟩ (.choosePermanents #[lootCard.id])
  let gMik := mustApply g ⟨0⟩ (.choosePermanents #[mikCard.id])
  sisayBoosted && onBattlefield gLoot "Loot, Exuberant Explorer" &&
    gMik.objects.any (fun o => o.name == "Mikaeus, the Lunarch" && o.zone == .graveyard ⟨0⟩)

/-!
## 403, 1764–1770 — Stella Lee, Wild Card
-/

#guard (sdsRuling 403).comment.contains "divides damage or distributes counters"
#guard (sdsRuling 1764).comment.contains "If Stella Lee was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (sdsRuling 1765).comment.contains "pay all costs and follow all normal timing rules for cards played from exile"
#guard (sdsRuling 1766).comment.contains "choose new ones"
#guard (sdsRuling 1767).comment.contains "copy will have the same mode or modes"
#guard (sdsRuling 1768).comment.contains "same value of X"
#guard (sdsRuling 1769).comment.contains "can't choose to pay any additional costs for the copy"
#guard (sdsRuling 1770).comment.contains "created on the stack, so it's not \"cast.\""

/- Rulings 1764, 1766, 1770: casting Stella Lee as spell #1 means the next spell
is spell #2 (triggering Stella's exile impulse); on spell #3 (Shock), tapping
Stella copies it on the stack (not cast, so cast triggers don't re-fire) and
both original + copy resolve (4 total damage). -/
#guard
  let g := addToHand (addToHand (addToHand sdsMain stellaLeeWildCard ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := withBlueMana (withRedMana g ⟨0⟩ 4) ⟨0⟩ 1
  -- Spell #1: Stella Lee (with haste so we can tap her on spell #3).
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Stella Lee, Wild Card").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Stella Lee, Wild Card").id #[Keyword.haste])
  -- Spell #2: Shock -> triggers Stella Lee's 2nd-spell impulse!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let secondExiled := g.objects.any (fun o => o.name == "Forest" && o.zone == .exile)
  -- Spell #3: Shock -> hold priority and tap Stella Lee to copy Shock!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let shockOnStack := g.stack.back!.objectId
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Stella Lee, Wild Card").id 0)
  let g := mustApply g ⟨0⟩ (.target (.card shockOnStack))
  let g := passBoth g -- resolve copy ability -> prompts to choose new targets (decline to keep opp)
  let g := mustApply g ⟨0⟩ .decline
  let g := Idle.settle g 20
  -- 3 shocks total dealt 6 damage -> opponent at 14 life; copy was NOT cast (spellsCast == 3).
  secondExiled && (g.player ⟨1⟩).life == 14 && GameEvent.spellsCast g.events g.turnNumber ⟨0⟩ == 3

/-!
## 76, 77, 107, 253–255, 1279, 1771 — Talon Gates of Madara
-/

#guard (sdsRuling 76).comment.contains "attacking or blocking creature that phases out is removed from combat"
#guard (sdsRuling 77).comment.contains "for as long as"
#guard (sdsRuling 107).comment.contains "remembered when they phase in"
#guard (sdsRuling 253).comment.contains "phase back in during their controller's untap step"
#guard (sdsRuling 254).comment.contains "treated as though they don't exist"
#guard (sdsRuling 255).comment.contains "doesn't cause any \"leaves the battlefield\" abilities"
#guard (sdsRuling 1279).comment.contains "Auras and Equipment attached to it also phase out"
#guard (sdsRuling 1771).comment.contains "If Talon Gates of Madara isn't still in your hand as that ability resolves, nothing happens"

/- Ruling 1771 & 254: activating Talon Gates of Madara's `{4}` hand ability puts
it onto the battlefield (triggering its ETB phase-out); if Talon Gates leaves
your hand before that ability resolves, nothing happens. -/
#guard
  let g0 := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 talonGatesOfMadara ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let tg := handCardNamed g0 ⟨0⟩ "Talon Gates of Madara"
  let gAct := mustApply g0 ⟨0⟩ (.activate tg.id 2)
  let gAct := mustApply gAct ⟨0⟩ .pay
  -- Normal resolution: Talon Gates enters the battlefield and phases out Grizzly Bears!
  let gNorm := passBoth gAct
  let gNorm := mustApply gNorm ⟨0⟩ (.target (.permanent (namedPermanent gNorm "Grizzly Bears").id))
  let gNorm := passBoth gNorm
  let normOk := onBattlefield gNorm "Talon Gates of Madara" &&
    !onBattlefield gNorm "Grizzly Bears" &&
    gNorm.objects.any (fun o => o.name == "Grizzly Bears" && o.status.phasedOut)
  -- Ruling 1771: if Talon Gates is discarded from hand before the ability resolves, nothing happens!
  let gDisc := (gAct.move tg.id (.graveyard ⟨0⟩) none (verb := some .discard)).1
  let gDisc := passBoth gDisc
  let leftHandNoOp := !onBattlefield gDisc "Talon Gates of Madara" &&
    gDisc.objects.any (fun o => o.name == "Talon Gates of Madara" && o.zone == .graveyard ⟨0⟩)
  normOk && leftHandNoOp

/-!
## 19, 20, 1555 — Tatyova, Benthic Druid
-/

/- Tatyova's Landfall triggers whenever a land enters under your control, gaining
1 life and drawing 1 card. -/
#guard
  let g := addPermanent sdsMain tatyovaBenthicDruid ⟨0⟩ ⟨0⟩
  let g := addToHand g island ⟨0⟩
  let handAfterPlay := (g.player ⟨0⟩).hand.size - 1
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Island").id)
  let g := passBoth g
  (g.player ⟨0⟩).life == 21 && (g.player ⟨0⟩).hand.size == handAfterPlay + 1

/-!
## 1772–1774 — Thada Adel, Acquisitor
-/

#guard (sdsRuling 1772).comment.contains "must search that player's library (and they must shuffle it)"
#guard (sdsRuling 1773).comment.contains "played using the normal timing rules for an artifact"
#guard (sdsRuling 1774).comment.contains "If you don't play the card before the turn ends, it simply remains exiled"

/- Rulings 1772–1774: Thada Adel has islandwalk; dealing combat damage searches
the damaged opponent's library for an artifact card, exiles it, shuffles their
library, and lets you play it until end of turn (not during combat without flash,
and it stays exiled if unplayed at end of turn). -/
#guard
  let oppRelic := fromOracle ["Opp Bauble", "{1}", "Artifact"]
  let g := addPermanent sdsMain thadaAdelAcquisitor ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToLibraryTop g oppRelic ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let thada := namedPermanent g "Thada Adel, Acquisitor"
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[thada.id])
  let g := passBoth g
  -- Islandwalk: Grizzly Bears cannot block Thada Adel!
  let cantBlock := !(g.apply ⟨1⟩ (.declareBlockers #[(bears.id, thada.id)])).isOk
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- combat damage -> Thada triggers
  let g := passBoth g -- resolve trigger -> search opponent's library!
  let relic := (g.objects.find? (fun o => o.name == "Opp Bauble")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  let exiledOk := g.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile)
  -- Ruling 1773: cannot cast sorcery-speed artifact during combat; CAN cast in postcombat main!
  let exObj := (g.objects.find? (fun o => o.name == "Opp Bauble" && o.zone == .exile)).get!
  let cantInCombat := !(withBlueMana g ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  let gMain := withBlueMana (skipTo g .postcombatMain 40) ⟨0⟩ 1
  let gCast := mustApply gMain ⟨0⟩ (.cast exObj.id)
  let gCast := mustApply gCast ⟨0⟩ .pay
  let gCast := passBoth gCast
  let castInMainOk := onBattlefield gCast "Opp Bauble" &&
    gCast.controllerOf (namedPermanent gCast "Opp Bauble") == some ⟨0⟩
  -- Ruling 1774: if not played before turn ends, it remains exiled and permission expires.
  let gNext := skipTo (sdsNextUpkeep (sdsNextUpkeep gMain)) .precombatMain 40
  let staysExiled := gNext.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile) &&
    !(withBlueMana gNext ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  cantBlock && exiledOk && cantInCombat && castInMainOk && staysExiled

/-!
## 1775–1777 — Torbran, Thane of Red Fell
-/

#guard (sdsRuling 1775).comment.contains "dealt by the same source as the original source of damage"
#guard (sdsRuling 1776).comment.contains "If all of the damage is prevented, Torbran's effect no longer applies"
#guard (sdsRuling 1777).comment.contains "divide the original amount before adding 2"

/- Rulings 1775–1777:
- Red spell (Shock) deals 2 + 2 = 4 damage to opponent; non-red source is unaffected.
- If all damage is prevented (prevent 2), Torbran's +2 does NOT apply (0 damage dealt).
- Trample: a 5/5 red creature with trample blocked by a 2/2 assigns 2 to blocker
  and 3 to defending player BEFORE adding 2 -> blocker takes 4, defender takes 5! -/
#guard
  let g := addPermanent sdsMain torbranThaneOfRedFell ⟨0⟩ ⟨0⟩
  -- 1775: Shock deals 4 damage to opponent (20 -> 16).
  let gShock := addToHand (withRedMana g ⟨0⟩ 1) shock ⟨0⟩
  let gShock := mustApply gShock ⟨0⟩ (.cast (handCardNamed gShock ⟨0⟩ "Shock").id)
  let gShock := mustApply gShock ⟨0⟩ (.target (.player ⟨1⟩))
  let gShock := mustApply gShock ⟨0⟩ .pay
  let gShock := passBoth gShock
  let shockOk := (gShock.player ⟨1⟩).life == 16
  -- 1776: preventing all 2 damage from Shock prevents Torbran's +2 (opponent stays at 20).
  let gPrev := g.createEffect
    (.prevention { id := { kind := .preventDamageGrantedBy, player := some ⟨1⟩ },
                   kind := .preventNextDamageToPlayer ⟨1⟩ 2 } .untilEndOfTurn)
  let gPrev := addToHand (withRedMana gPrev ⟨0⟩ 1) shock ⟨0⟩
  let gPrev := mustApply gPrev ⟨0⟩ (.cast (handCardNamed gPrev ⟨0⟩ "Shock").id)
  let gPrev := mustApply gPrev ⟨0⟩ (.target (.player ⟨1⟩))
  let gPrev := mustApply gPrev ⟨0⟩ .pay
  let gPrev := passBoth gPrev
  -- Opponent chooses to apply prevention first (preventing 2 -> 0 -> Torbran no longer applies!).
  let gPrev : Game :=
    match gPrev.pending with
    | .chooseReplacement p opts =>
      match opts.find? (fun (rid : ReplacementId) => rid.kind == .preventDamageGrantedBy) with
      | some rid => mustApply gPrev p (.chooseReplacement rid)
      | none => gPrev
    | _ => gPrev
  let prevOk := (gPrev.player ⟨1⟩).life == 20
  -- 1777: 5/5 red trample creature blocked by 2/2 assigns 2 to blocker, 3 to defender -> 4 to blocker, 5 to defender!
  let bigRed := fromOracle ["Red Trample Beast", "{3}{R}{R}", "Creature — Beast", "5/5", "Trample"]
  let gTr := addPermanent (addPermanent g bigRed ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gTr := passBoth (skipTo gTr .beginningOfCombat 40)
  let beast := namedPermanent gTr "Red Trample Beast"
  let bears := namedPermanent gTr "Grizzly Bears"
  let gTr := mustApply gTr ⟨0⟩ (.declareAttackers #[beast.id])
  let gTr := passBoth gTr
  let gTr := mustApply gTr ⟨1⟩ (.declareBlockers #[(bears.id, beast.id)])
  let gTr := passBoth gTr
  let gTr := Idle.settle gTr 20
  let trampleOk := !onBattlefield gTr "Grizzly Bears" && (gTr.player ⟨1⟩).life == 15 &&
    gTr.log.any (·.contains "Red Trample Beast deals 4 combat damage to Grizzly Bears") &&
    gTr.log.any (·.contains "Red Trample Beast tramples for 5 to Nissa")
  shockOk && prevOk && trampleOk

end Mtg.Engine.SdsRulingTests
