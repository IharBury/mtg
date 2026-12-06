import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings `1829–1875` on MBC cards
(`Balefang the Unslayable` through `Homer, the Hermit`), tagged with their ids
in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbcRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1829–1830 — Balefang the Unslayable
-/

#guard (mbcRuling 1829).comment.contains "Baneslayer Angel"
#guard (mbcRuling 1830).comment.contains "must attack a player other than the controller"

/- Rulings 1829–1830: Balefang's ETB gives target opponent a tapped Baneslayer
Angel token (5/5 flying first strike lifelink protection from Demons & Dragons)
that is goaded indefinitely; Balefang also prevents players from gaining life. -/
#guard
  let g := addToHand (withRedMana mbcMain ⟨0⟩ 5) balefangTheUnslayable ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Balefang the Unslayable").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB targets opponent
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  let angel := namedPermanent g "Baneslayer Angel"
  let angelOk := angel.printed.isToken && angel.status.tapped &&
    g.controllerOf angel == some ⟨1⟩ &&
    g.power angel == 5 && g.toughness angel == 5 &&
    g.hasFlying angel && g.hasFirstStrike angel && g.hasLifelink angel &&
    angel.status.goaded
  let noLifeGain := ((g.gainLife ⟨1⟩ 5).player ⟨1⟩).life == 20
  angelOk && noLifeGain

/-!
## 1831 — Chira, All In
-/

#guard (mbcRuling 1831).comment.contains "only when an effect instructs you to flip one or more coins"

/- Ruling 1831: Discarding at random triggers Chira (+1/+1 counter + tapped
Treasure token), while a normal non-random discard does NOT trigger Chira. -/
#guard
  let randDisc := fromOracle ["Random Discard Test", "{R}", "Sorcery", "Discard a card at random."]
  let normDisc := fromOracle ["Normal Discard Test", "{R}", "Sorcery", "Discard a card."]
  let g0 := addPermanent mbcMain chiraAllIn ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (withRedMana g0 ⟨0⟩ 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Random discard triggers Chira
  let gR := addToHand g0 randDisc ⟨0⟩
  let gR := mustApply gR ⟨0⟩ (.cast (handCardNamed gR ⟨0⟩ "Random Discard Test").id)
  let gR := Idle.settle (mustApply gR ⟨0⟩ .pay) 20
  let randOk := (namedPermanent gR "Chira, All In").status.plusOnePlusOne == 1 &&
    (gR.permanentsOf ⟨0⟩).any (fun o => gR.hasSubtype o .treasure && o.status.tapped)
  -- Normal discard does NOT trigger Chira
  let gN := addToHand g0 normDisc ⟨0⟩
  let gN := mustApply gN ⟨0⟩ (.cast (handCardNamed gN ⟨0⟩ "Normal Discard Test").id)
  let gN := mustApply gN ⟨0⟩ .pay
  let gN := passBoth gN
  let gN := Idle.settle (mustApply gN ⟨0⟩ (.discard (handCardNamed gN ⟨0⟩ "Mountain").id)) 10
  let normOk := (namedPermanent gN "Chira, All In").status.plusOnePlusOne == 0 &&
    !(gN.permanentsOf ⟨0⟩).any (fun o => gN.hasSubtype o .treasure)
  randOk && normOk

/-!
## 1832–1833 — Dragon's Smile
-/

#guard (mbcRuling 1832).comment.contains "alternative cost of {0}"
#guard (mbcRuling 1833).comment.contains "follow all timing rules and pay all costs"

/- Rulings 1832–1833: Once during each of your turns, Dragon's Smile lets you
pay `{0}` instead of the mana cost for a spell you cast from exile; mandatory
additional costs must still be paid, a second exiled spell the same turn does
not get `{0}`, and lands played from exile follow normal timing rules. -/
#guard
  let costlySac := fromOracle ["Sac Draw Test", "{3}{R}", "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.", "Draw a card."]
  let g0 := addPermanent mbcMain dragonsSmile ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (g0, ex1) := g0.allocObject costlySac ⟨0⟩ .exile none
  let (g0, ex2) := g0.allocObject hillGiant ⟨0⟩ .exile none
  let g0 := g0.createEffect (.playPermission ex1.id { player := ⟨0⟩ })
  let g0 := g0.createEffect (.playPermission ex2.id { player := ⟨0⟩ })
  let hBefore := handSize g0 ⟨0⟩
  -- Cast ex1 from exile with Dragon's Smile's {0} alt cost; must still sacrifice Grizzly Bears!
  let g1 := mustApply g0 ⟨0⟩ (.cast ex1.id)
  let altPromptOpen := g1.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  let g1 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g1 := mustApply g1 ⟨0⟩ .pay
  -- Mandatory sacrifice cost prompt opens (no mana needed!)
  let bear := namedPermanent g1 "Grizzly Bears"
  let g1 := mustApply g1 ⟨0⟩ (.sacrifice bear.id)
  let g1 := passBoth g1
  let firstFreeWithSac := altPromptOpen && !onBattlefield g1 "Grizzly Bears" && handSize g1 ⟨0⟩ == hBefore + 1
  -- Second spell from exile this turn does NOT offer Dragon's Smile's {0} alt cost!
  let g2 := mustApply g1 ⟨0⟩ (.cast ex2.id)
  let secondNotFree := g2.pending == .activateManaAbilities ⟨0⟩
  firstFreeWithSac && secondNotFree

/-!
## 1834–1837 — Jabs, Mistress of Mockery
-/

#guard (mbcRuling 1834).comment.contains "Triggered abilities use the word"
#guard (mbcRuling 1835).comment.contains "also unaffected by Jabs's"
#guard (mbcRuling 1836).comment.contains "causes the ability to trigger an additional time"
#guard (mbcRuling 1837).comment.contains "linked abilities"

/- Rulings 1834–1837: A triggered ability of a permanent you control but don't
own triggers an additional time under Jabs, whereas a permanent you both own
and control triggers only once. -/
#guard
  let atkDraw := fromOracle ["Borrowed Scout", "{1}{U}", "Creature — Human", "2/2",
    "Whenever Borrowed Scout attacks, draw a card."]
  let g := addPermanent mbcMain jabsMistressOfMockery ⟨0⟩ ⟨0⟩
  -- Owned by player 1, controlled by player 0!
  let g := addPermanent g atkDraw ⟨1⟩ ⟨0⟩
  let scout := namedPermanent g "Borrowed Scout"
  let hBefore := handSize g ⟨0⟩
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[scout.id] (some ⟨1⟩))
  let twoTriggers := g.waitingTriggers.size == 2 || g.stack.size == 2
  let g := Idle.settle g 20
  twoTriggers && handSize g ⟨0⟩ == hBefore + 2

/-!
## 1838 — Joven and Chandler
-/

#guard (mbcRuling 1838).comment.contains "mana value of the artifact as it last existed on the battlefield"

/- Ruling 1838: When an artifact goes to a graveyard from the battlefield,
Joven and Chandler gets +1/+1 counters equal to its mana value. -/
#guard
  let bigRelic := fromOracle ["Gilded Relic", "{4}", "Artifact"]
  let g := addPermanent mbcMain jovenAndChandler ⟨0⟩ ⟨0⟩
  let g := addPermanent g bigRelic ⟨1⟩ ⟨1⟩
  let g := g.destroyPermanent (namedPermanent g "Gilded Relic")
  let g := Idle.settle g 20
  (namedPermanent g "Joven and Chandler").status.plusOnePlusOne == 4

/-!
## 1839–1840 — Matoc, Lavamancer
-/

#guard (mbcRuling 1839).comment.contains "follow all timing rules and pay all costs"
#guard (mbcRuling 1840).comment.contains "exactly 2 damage to multiple permanents"

/- Rulings 1839–1840: Matoc's activated ability deals 2 damage -> triggers Matoc
once, exiling the top card of your library and letting you play it until the end
of your next turn; dealing 2 damage simultaneously to multiple recipients still
triggers Matoc only once! -/
#guard
  let sweep2 := fromOracle ["Sweep Two", "{1}{R}", "Sorcery", "Sweep Two deals 2 damage to each creature."]
  let g := addPermanent mbcMain matocLavamancer ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := addToLibraryTop (addToLibraryTop g mountain ⟨0⟩) forest ⟨0⟩
  let g := addToHand (withRedMana g ⟨0⟩ 2) sweep2 ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Sweep Two").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  -- Exactly 1 card exiled (Forest), not 3!
  let exiledByMatoc := g.objects.filter (fun o => o.zone == .exile && o.name == "Forest")
  let mountainStillInLib := !inExile g "Mountain"
  exiledByMatoc.size == 1 && mountainStillInLib && g.mayPlay ⟨0⟩ exiledByMatoc[0]!

/-!
## 1841 — The Unluckiest Planeswalker
-/

#guard (mbcRuling 1841).comment.contains "doesn't target the player the Aura will enchant"

/- Ruling 1841: The Unluckiest Planeswalker's +1 adds mana whose rider creates
a 1/1 red Gremlin when spent to cast an Aura; its -3 moves an Aura attached to
you onto an opponent with hexproof (doesn't target!), while refusing an opponent
with protection from black (can't legally enchant). -/
#guard
  let curseAura := fromOracle ["Test Curse", "{1}{B}", "Enchantment — Aura Curse",
    "Enchant player", "If enchanted player would lose life, they lose twice that much life instead."]
  let oppHex := fromOracle ["Player Hexproof", "{W}", "Enchantment", "You have hexproof."]
  let g0 := enterPermanent mbcMain theUnluckiestPlaneswalker ⟨0⟩
  let g0 := addPermanent g0 oppHex ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 curseAura ⟨1⟩ ⟨1⟩
  let curse := namedPermanent g0 "Test Curse"
  let g0 := g0.attachAuraToPlayer curse ⟨0⟩
  let upw := namedPermanent g0 "The Unluckiest Planeswalker"
  -- -3 moves Test Curse from player 0 onto hexproof player 1!
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate upw.id 1))
  let movedOntoHexproof := (namedPermanent g1 "Test Curse").attachedToPlayer == some ⟨1⟩
  -- +1 adds mana of any color; spending it to cast an Aura creates a 1/1 red Gremlin!
  let whiteAura := fromOracle ["Simple Aura", "{W}", "Enchantment — Aura",
    "Enchant creature", "Enchanted creature gets +1/+1."]
  let g2 := enterPermanent mbcMain theUnluckiestPlaneswalker ⟨0⟩
  let g2 := addPermanent g2 grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 whiteAura ⟨0⟩
  let g2 := passBoth (mustApply g2 ⟨0⟩ (.activate (namedPermanent g2 "The Unluckiest Planeswalker").id 0))
  let g2 := mustApply g2 ⟨0⟩ (.chooseMode 0) -- choose white mana
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Simple Aura").id)
  let g2 := mustApply g2 ⟨0⟩ (.target (.permanent (namedPermanent g2 "Grizzly Bears").id))
  let g2 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let gremlinCreated := (g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken &&
    (g2.subtypes o).any (fun s => CardSubtype.ofOracle? "Gremlin" == some s))
  movedOntoHexproof && gremlinCreated

/-!
## 1842–1843 — Autumn Willow, Harmony
-/

#guard (mbcRuling 1842).comment.contains "land creature including {T} in its cost"
#guard (mbcRuling 1843).comment.contains "triggered mana ability"

/- Rulings 1842–1843: Autumn Willow creates a 1/1 green Forest Dryad land
creature token (affected by summoning sickness on the turn it enters!); next
turn, tapping that land creature for mana adds an extra `{G}` immediately
without using the stack (triggered mana ability), while tapping an ordinary
noncreature Forest adds only 1 `{G}`. -/
#guard
  let g := addToHand (withGreenMana mbcMain ⟨0⟩ 5) autumnWillowHarmony ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Autumn Willow, Harmony").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let dryad0 := ((g.permanentsOf ⟨0⟩).find? (fun o => g.hasSubtype o .dryad && g.isLand o && g.isCreature o)).get!
  let sickTurn1 := !(g.apply ⟨0⟩ (.tapForMana dryad0.id (.colored .green))).isOk
  -- Advance to Player 0's next main phase so Dryad is no longer summoning sick
  let g := skipTo (mbcNextUpkeep (mbcNextUpkeep g)) .precombatMain 20
  let dryad := ((g.permanentsOf ⟨0⟩).find? (fun o => g.hasSubtype o .dryad && g.isLand o && g.isCreature o)).get!
  let g := addPermanent g forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g "Forest"
  -- Tap Forest Dryad: adds {G}{G} directly, stack stays empty!
  let g1 := mustApply g ⟨0⟩ (.tapForMana dryad.id (.colored .green))
  let dryadOk := g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.get (.colored .green) == 2
  -- Tap regular Forest: adds only {G}
  let g2 := mustApply g ⟨0⟩ (.tapForMana f.id (.colored .green))
  let forestOk := (g2.player ⟨0⟩).manaPool.get (.colored .green) == 1
  sickTurn1 && dryadOk && forestOk

/-!
## 1844–1852 — Glava, Five-Advents Mage
-/

#guard (mbcRuling 1844).comment.contains "Endless One"
#guard (mbcRuling 1845).comment.contains "additional costs that include {X}"
#guard (mbcRuling 1846).comment.contains "not the mana symbol {X}"
#guard (mbcRuling 1847).comment.contains "Activated abilities contain a colon"
#guard (mbcRuling 1848).comment.contains "doesn't change the amount of mana you have to pay"
#guard (mbcRuling 1849).comment.contains "order in which you choose to put the triggered abilities on the stack"
#guard (mbcRuling 1850).comment.contains "won't affect the number of targets"
#guard (mbcRuling 1851).comment.contains "division of that damage is declared during the casting"
#guard (mbcRuling 1852).comment.contains "X is 0 for the purpose of determining the mana value of a permanent"

/- Rulings 1844–1852: Casting a permanent spell with `{X}` in its mana cost
(paying X=0, costing 0 mana!) triggers Glava -> accepting sets X=5 so it enters
with five +1/+1 counters (while its battlefield mana value is still 0!).
Activating a non-mana ability with `{X}` in its cost (paying X=0) also triggers
Glava -> accepting sets X=5! Once-each-turn cap prevents doing it twice in one turn. -/
#guard
  let endlessOne := fromOracle ["Endless One Test", "{X}", "Creature — Eldrazi", "0/0",
    "Endless One Test enters with X +1/+1 counters on it."]
  let xActiv := fromOracle ["X Cannon", "{2}", "Artifact",
    "{X}, {T}: X Cannon deals X damage to any target."]
  let g0 := addPermanent mbcMain glavaFiveAdventsMage ⟨0⟩ ⟨0⟩
  -- 1. Permanent spell with {X} in mana cost: cast for X=0, Glava sets X=5!
  let g1 := addToHand g0 endlessOne ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Endless One Test").id)
  let g1 := mustApply g1 ⟨0⟩ (.chooseX 0)
  let g1 := passBoth g1 -- Glava trigger resolves -> choose accept to set X = 5!
  let g1 := mustApply g1 ⟨0⟩ .accept
  let g1 := passBoth g1 -- Endless One resolves with X = 5!
  let eo := namedPermanent g1 "Endless One Test"
  let spellXOk := eo.status.plusOnePlusOne == 5 && g1.objectManaValue eo == 0
  -- 2. Activated non-mana ability with {X}: activate for X=0, Glava sets X=5 -> deals 5 damage!
  let g2 := addPermanent g0 xActiv ⟨0⟩ ⟨0⟩
  let cannon := namedPermanent g2 "X Cannon"
  let g2 := mustApply g2 ⟨0⟩ (.activate cannon.id 0)
  let g2 := mustApply g2 ⟨0⟩ (.chooseX 0)
  let g2 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := passBoth g2 -- Glava trigger resolves
  let g2 := mustApply g2 ⟨0⟩ .accept -- X becomes 5!
  let g2 := passBoth g2 -- X Cannon ability resolves dealing 5 damage!
  let activXOk := (g2.player ⟨1⟩).life == 15
  spellXOk && activXOk

/-!
## 1853 — Greensleeves
-/

#guard (mbcRuling 1853).comment.contains "Giant Badger"

/- Ruling 1853: Greensleeves's +2 creates a Giant Badger token (2/2 Badger that
gets +2/+2 until end of turn whenever it blocks). -/
#guard
  let g := enterPermanent mbcMain greensleeves ⟨0⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate (namedPermanent g "Greensleeves").id 0))
  let badger := namedPermanent g "Giant Badger"
  badger.printed.isToken && g.power badger == 2 && g.toughness badger == 2 &&
    (g.subtypes badger).any (fun s => CardSubtype.ofOracle? "Badger" == some s) &&
    !badger.printed.triggeredAbilities.isEmpty

/-!
## 1854–1855 — Maular, the Next Evolution
-/

#guard (mbcRuling 1854).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (mbcRuling 1855).comment.contains "gets +X/+Y"

/- Rulings 1854–1855: Maular (10/10, MV 7) attacking triggers its ability,
doubling its power and toughness to 20/20 (+10/+10); a creature with `{X}` in
its mana cost on the battlefield has X = 0 for mana value. -/
#guard
  let g := addPermanent mbcMain maularTheNextEvolution ⟨0⟩ ⟨0⟩
  let m := namedPermanent g "Maular, the Next Evolution"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[m.id] (some ⟨1⟩))
  let g := passBoth g -- Maular attack trigger resolves
  g.power (namedPermanent g "Maular, the Next Evolution") == 20 &&
    g.toughness (namedPermanent g "Maular, the Next Evolution") == 20

/-!
## 1856 — Meatsqueak, Hoard Lord
-/

#guard (mbcRuling 1856).comment.contains "between zero and six Foods"

/- Ruling 1856: Meatsqueak gives Squirrels +0/+0 at 6 Foods, +3/+3 at 7 Foods,
and +6/+6 at 14 Foods. -/
#guard
  let g0 := addPermanent mbcMain meatsqueakHoardLord ⟨0⟩ ⟨0⟩
  let g6 := (List.range 6).foldl (fun g _ => (g.createOneToken ⟨0⟩ foodToken).1) g0
  let g7 := (g6.createOneToken ⟨0⟩ foodToken).1
  let g14 := (List.range 7).foldl (fun g _ => (g.createOneToken ⟨0⟩ foodToken).1) g7
  g6.power (namedPermanent g6 "Meatsqueak, Hoard Lord") == 2 &&
    g7.power (namedPermanent g7 "Meatsqueak, Hoard Lord") == 5 &&
    g7.toughness (namedPermanent g7 "Meatsqueak, Hoard Lord") == 6 &&
    g14.power (namedPermanent g14 "Meatsqueak, Hoard Lord") == 8

/-!
## 1857 — Arzakon
-/

#guard (mbcRuling 1857).comment.contains "Black Lotus"

/- Ruling 1857: Arzakon's -3 creates a Black Lotus token ({0} artifact with
"{T}, Sacrifice this token: Add three mana of any one color."). -/
#guard
  let g := enterPermanent mbcMain arzakon ⟨0⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate (namedPermanent g "Arzakon").id 1))
  let lotus := namedPermanent g "Black Lotus"
  let g := mustApply g ⟨0⟩ (.activateManaAbility lotus.id 0 #[.colored .blue, .colored .blue, .colored .blue] #[])
  lotus.printed.isToken && !onBattlefield g "Black Lotus" &&
    (g.player ⟨0⟩).manaPool.get (.colored .blue) == 3

/-!
## 1858–1862 — Ashaya's Enduring Bond (Legendary Sorcery, CR 205.4e)
-/

#guard (mbcRuling 1858).comment.contains "normal rules for a commander"
#guard (mbcRuling 1859).comment.contains "unless you control a legendary creature or a legendary planeswalker"
#guard (mbcRuling 1860).comment.contains "carries no additional rules"
#guard (mbcRuling 1861).comment.contains "combined mana cost of its two halves"
#guard (mbcRuling 1862).comment.contains "Galvanic Giant"

/- Rulings 1858–1862: Ashaya's Enduring Bond is a legendary sorcery that can be
your commander: cannot be cast without controlling a legendary creature or
planeswalker; once cast with one (3 mana spent -> discover 3), losing the
legendary creature before resolution does NOT stop it from resolving and
discovering a MV <= 3 nonland card! -/
#guard
  let g0 := addToHand (withRedMana (withGreenMana mbcMain ⟨0⟩ 3) ⟨0⟩ 3) ashayasEnduringBond ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let bondId := (handCardNamed g0 ⟨0⟩ "Ashaya's Enduring Bond").id
  -- Cannot cast without a legendary creature or planeswalker
  let blockedWithoutLegend := !(g0.apply ⟨0⟩ (.cast bondId)).isOk
  -- With a legendary creature, casting succeeds; even if that legend dies before resolution, discover still resolves!
  let g1 := addPermanent g0 blorTheImpervious ⟨0⟩ ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast bondId)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := g1.moveToOwnerGraveyard (namedPermanent g1 "Blor the Impervious") "removed"
  let g1 := passBoth g1 -- discover 3 hits Grizzly Bears (MV 2)
  let g1 := mustApply g1 ⟨0⟩ (.cast (g1.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!.id)
  let g1 := Idle.settle g1 20
  blockedWithoutLegend && onBattlefield g1 "Grizzly Bears"

/-!
## 1863–1866 — Chief Magistrate of Mercadia
-/

#guard (mbcRuling 1863).comment.contains "game starts with no monarch"
#guard (mbcRuling 1864).comment.contains "original characteristics of the token"
#guard (mbcRuling 1865).comment.contains "token enters as whatever that creature token copied"
#guard (mbcRuling 1866).comment.contains "enters-the-battlefield abilities of the copied token"

/- Rulings 1863–1866: The game starts with no monarch; Chief Magistrate entering
makes you the monarch, and on your upkeep creates a 2/1 haste Goblin token and
then copies each creature token you control (yielding 2 Goblins!). -/
#guard
  let startsNoMonarch := mbcMain.players.all (!·.isMonarch)
  let g := addToHand (withWhiteMana (withRedMana mbcMain ⟨0⟩ 3) ⟨0⟩ 3) chiefMagistrateOfMercadia ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Chief Magistrate of Mercadia").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let becameMonarch := (g.player ⟨0⟩).isMonarch
  -- Advance past Turn 1's monarch end-step trigger and Turn 2 into Player 0's Turn 3 upkeep!
  let g := Idle.settle (mbcNextUpkeep (mbcNextUpkeep (Idle.settle (skipTo g .end 20) 20))) 30
  let goblins := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g.hasSubtype o .goblin)
  startsNoMonarch && becameMonarch && goblins.size == 2

/-!
## 1867–1871 — Elda, Conjurer of Spectacle (Demonstrate, CR 702.144)
-/

#guard (mbcRuling 1867).comment.contains "choose whether to make a copy as the demonstrate ability resolves"
#guard (mbcRuling 1868).comment.contains "that copy goes on top of the stack"
#guard (mbcRuling 1869).comment.contains "opponent will know the targets of your original spell and your copy"
#guard (mbcRuling 1870).comment.contains "opponent's copy will resolve first, then your copy will resolve"
#guard (mbcRuling 1871).comment.contains "choose not to copy it, no opponent will get to copy it"

/- Rulings 1867–1871: Elda grants demonstrate to your first nonlegendary creature
spell each turn. Accepting creates your copy then opponent's copy ON TOP of the
stack (opponent's copy resolves first, then yours, then the original spell!);
declining creates NO copy for either player; a legendary creature does NOT get
demonstrate. -/
#guard
  let g0 := addPermanent mbcMain eldaConjurerOfSpectacle ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withGreenMana g0 ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let gCast := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Grizzly Bears").id)
  let gCast := mustApply gCast ⟨0⟩ .pay
  let gTrig := passBoth gCast -- demonstrate trigger resolves -> BoolChoiceKind.demonstrateCopy
  -- Ruling 1871: declining gives neither player a copy
  let gDecl := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 20
  let declOk := ((gDecl.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).size == 1 &&
    ((gDecl.permanentsOf ⟨1⟩).filter (·.name == "Grizzly Bears")).size == 0
  -- Rulings 1867–1870: accepting puts caster's copy above original and opponent's copy on top!
  let gAcc := mustApply gTrig ⟨0⟩ .accept
  let topIsOppCopy := match gAcc.stack.back? with
    | some e => e.controller == ⟨1⟩ && (gAcc.object! e.objectId).isCopy
    | none => false
  let stackOrderOk := gAcc.stack.size == 3 && topIsOppCopy &&
    gAcc.stack[1]!.controller == ⟨0⟩ && (gAcc.object! gAcc.stack[1]!.objectId).isCopy &&
    gAcc.stack[0]!.controller == ⟨0⟩ && !(gAcc.object! gAcc.stack[0]!.objectId).isCopy
  let gEnd := Idle.settle gAcc 20
  let resolvedTokensOk :=
    ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).size == 2 &&
    ((gEnd.permanentsOf ⟨1⟩).filter (fun o => o.name == "Grizzly Bears" && o.printed.isToken)).size == 1
  declOk && stackOrderOk && resolvedTokensOk

/-!
## 1872–1873 — Feroz, Ulgrotha's Warden
-/

#guard (mbcRuling 1872).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (mbcRuling 1873).comment.contains "Feroz's Ban"

/- Rulings 1872–1873: Feroz's 0 ability lets you put a permanent card with `{X}`
and MV <= 4 from hand onto the battlefield (X = 0); Feroz's -7 creates a Feroz's
Ban token that makes creature spells cost `{2}` more to cast. -/
#guard
  let g := enterPermanent mbcMain ferozUlgrothasWarden ⟨0⟩
  let fz := namedPermanent g "Feroz, Ulgrotha's Warden"
  let g := g.recordPutCounters fz.id .loyalty 2 (byPlayer := some ⟨0⟩)
  let g := passBoth (mustApply g ⟨0⟩ (.activate fz.id 2))
  let ban := namedPermanent g "Feroz's Ban"
  let g := addToHand g grizzlyBears ⟨0⟩
  let bearCard := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let increasedCost := g.playManaCost bearCard bearCard.printed
  ban.printed.isToken && increasedCost.genericCount == 3

/-!
## 1874–1875 — Homer, the Hermit
-/

#guard (mbcRuling 1874).comment.contains "calculated only once, as Homer's ability resolves"
#guard (mbcRuling 1875).comment.contains "each landfall ability of the permanents you control will trigger"

/- Rulings 1874–1875: Homer's landfall mills target player twice the number of
Crabs/Lobsters/etc. you control at resolution (Homer alone = 1 Crab -> mills 2). -/
#guard
  let g := addPermanent mbcMain homerTheHermit ⟨0⟩ ⟨0⟩
  let g := addToHand g island ⟨0⟩
  let libBefore := (g.player ⟨1⟩).library.size
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Island").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  (g.player ⟨1⟩).library.size == libBefore - 2

end Mtg.Engine.MbcRulingTests
