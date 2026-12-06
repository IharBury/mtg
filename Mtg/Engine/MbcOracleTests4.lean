import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings `1876–1923` on MBC cards
(`Itazura, Lingering Wick` through `Jeweled Amulet`), tagged with their ids in
`uniqueOracleRulings`.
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

private def passAll3 (g : Game) : Game :=
  applyIdle (applyIdle (applyIdle g))

/-!
## 1876–1880 — Itazura, Lingering Wick
-/

#guard (mbcRuling 1876).comment.contains "exiled face up by default"
#guard (mbcRuling 1877).comment.contains "keeps their number secret until all players simultaneously reveal"
#guard (mbcRuling 1878).comment.contains "while Itazura's ability is resolving"
#guard (mbcRuling 1879).comment.contains "must choose 0 as the value of X"
#guard (mbcRuling 1880).comment.contains "can't choose to cast it for any alternative costs"

/- Rulings 1876–1880: At upkeep, Itazura exiles top 3 cards, opponents secretly
bid numbers (in 3-player game, tie lets controller choose among tied winners),
Itazura deals that much damage to the chosen winner, winner may cast one exiled
spell without paying its mana cost during resolution, and controller puts an
uncast exiled card into hand! -/
#guard
  let g0 := skipTo threeStarted .precombatMain 40
  let g0 := addPermanent g0 itazuraLingeringWick ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) mountain ⟨0⟩
  -- Advance to Player 0's next upkeep (3 players -> 3 turns around)
  let g := skipTo g0 .end 40
  let g := passAll3 g
  let g := skipTo g .end 40
  let g := passAll3 g
  let g := skipTo g .end 40
  let g := passAll3 g
  let g := passAll3 g -- Itazura upkeep trigger resolves!
  -- Player 1 bids 3, Player 2 bids 3 (tie!) -> Player 0 chooses Player 2 (mode 1)
  let g := mustApply g ⟨1⟩ (.chooseX 3)
  let g := mustApply g ⟨2⟩ (.chooseX 3)
  let tieOpen := match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.secretBidWinner _ 3)) => true
    | _ => false
  let g := mustApply g ⟨0⟩ (.chooseMode 1) -- choose Player 2
  -- Player 2 took 3 damage and may cast one of the exiled cards for free (casts Grizzly Bears)
  let bear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let g := mustApply g ⟨2⟩ (.cast bear.id)
  -- Player 0 puts Hill Giant into hand
  let hg := (g.objects.find? (fun o => o.zone == .exile && o.name == "Hill Giant")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[hg.id])
  let g := Idle.settle g 30
  tieOpen && (g.player ⟨2⟩).life == 17 && (g.player ⟨1⟩).life == 20 &&
    onBattlefield g "Grizzly Bears" && g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨2⟩ &&
    inHand g ⟨0⟩ "Hill Giant"

/-!
## 1881–1885 — Jandor, Fortuned Traveler (Saddle, CR 702.171)
-/

#guard (mbcRuling 1881).comment.contains "\"Saddled\" isn't an ability"
#guard (mbcRuling 1882).comment.contains "can attack or block as normal even if they aren't saddled"
#guard (mbcRuling 1883).comment.contains "copy won't be saddled"
#guard (mbcRuling 1884).comment.contains "even if that permanent is already saddled"
#guard (mbcRuling 1885).comment.contains "still draw a card and create a Food token"

/- Rulings 1881–1885: Jandor makes a Beast a Mount with saddle 2; tapping
another creature with power >= 2 saddles it (even if already saddled!); losing
abilities doesn't stop it from being saddled; attacking while saddled gives
+2/+2, draws a card, and creates a Food (even if the creature leaves before the
trigger resolves); cleanup clears saddled. -/
#guard
  let testBeast := fromOracle ["Test Beast", "{2}{G}", "Creature — Beast", "3/3"]
  let g := addPermanent mbcMain jandorFortunedTraveler ⟨0⟩ ⟨0⟩
  let g := addPermanent g testBeast ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let beast := namedPermanent g "Test Beast"
  let bear := namedPermanent g "Grizzly Bears"
  let hg := namedPermanent g "Hill Giant"
  let isMount := (g.subtypes beast).any (fun s => CardSubtype.ofOracle? "Mount" == some s)
  -- Saddle Test Beast using Grizzly Bears (power 2)
  let g := mustApply g ⟨0⟩ (.activate beast.id 0)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[bear.id])
  let g := passBoth g
  let saddledOnce := (namedPermanent g "Test Beast").status.saddled
  -- Ruling 1884: can saddle again even when already saddled!
  let g := mustApply g ⟨0⟩ (.activate beast.id 0)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[hg.id])
  let g := passBoth g
  let saddledTwice := (namedPermanent g "Test Beast").status.saddled
  -- Ruling 1885: attack with saddled Test Beast, remove it before trigger resolves -> still draw + Food!
  let hBefore := handSize g ⟨0⟩
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[beast.id] (some ⟨1⟩))
  let g := g.moveToOwnerGraveyard (namedPermanent g "Test Beast") "removed"
  let g := passBoth g
  let resolvedWithoutCreature := handSize g ⟨0⟩ == hBefore + 1 &&
    (g.permanentsOf ⟨0⟩).any (fun o => g.hasSubtype o .food)
  -- Ruling 1881: cleanup clears saddled designation!
  let gClean := addPermanent mbcMain jandorFortunedTraveler ⟨0⟩ ⟨0⟩
  let gClean := addPermanent gClean testBeast ⟨0⟩ ⟨0⟩
  let gClean := addPermanent gClean grizzlyBears ⟨0⟩ ⟨0⟩
  let bC := namedPermanent gClean "Test Beast"
  let gClean := passBoth (mustApply (mustApply gClean ⟨0⟩ (.activate bC.id 0)) ⟨0⟩ (.choosePermanents #[(namedPermanent gClean "Grizzly Bears").id]))
  let saddledPreCleanup := (namedPermanent gClean "Test Beast").status.saddled
  let gClean := mbcNextUpkeep gClean
  let clearedAtCleanup := !(namedPermanent gClean "Test Beast").status.saddled
  isMount && saddledOnce && saddledTwice && resolvedWithoutCreature && saddledPreCleanup && clearedAtCleanup

/-!
## 1886 — Lyna, Veil of Vengeance
-/

#guard (mbcRuling 1886).comment.contains "multiple evasion abilities, such as shadow and flying"

/- Ruling 1886: Lyna puts a shadow counter on another creature; a creature with
both shadow and flying can only be blocked by a creature with BOTH shadow and
flying (or reach). -/
#guard
  let flyingCr := fromOracle ["Wind Bird", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
  let shadowOnly := fromOracle ["Shadow Walker", "{1}{B}", "Creature — Spirit", "2/2", "Shadow"]
  let shadowFlyer := fromOracle ["Shadow Drake", "{2}{U}", "Creature — Drake", "2/2", "Flying, shadow"]
  let g := addPermanent mbcMain lynaVeilOfVengeance ⟨0⟩ ⟨0⟩
  let g := addPermanent g flyingCr ⟨0⟩ ⟨0⟩
  let g := addPermanent g shadowOnly ⟨1⟩ ⟨1⟩
  let g := addPermanent g shadowFlyer ⟨1⟩ ⟨1⟩
  let lyna := namedPermanent g "Lyna, Veil of Vengeance"
  let bird := namedPermanent g "Wind Bird"
  let g := withBlueMana g ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.activate lyna.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bird.id))
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[bird.id] (some ⟨1⟩))
  let g := passBoth g
  let sOnly := namedPermanent g "Shadow Walker"
  let sFly := namedPermanent g "Shadow Drake"
  let blockedByShadowOnly := (g.apply ⟨1⟩ (.declareBlockers #[(sOnly.id, bird.id)])).isOk
  let blockedByShadowFlyer := (g.apply ⟨1⟩ (.declareBlockers #[(sFly.id, bird.id)])).isOk
  !blockedByShadowOnly && blockedByShadowFlyer

/-!
## 1887 — The Madcap Jester
-/

#guard (mbcRuling 1887).comment.contains "follow all timing rules and pay all costs"

/- Ruling 1887: In a 3-player game, The Madcap Jester attacking makes BOTH
opponents exile the top card of their libraries simultaneously, and its second
ability grants play permission (with mana of any type) for BOTH exiled cards! -/
#guard
  let g := skipTo threeStarted .precombatMain 40
  let g := addPermanent g theMadcapJester ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g grizzlyBears ⟨1⟩
  let g := addToLibraryTop g hillGiant ⟨2⟩
  let jester := namedPermanent g "The Madcap Jester"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[jester.id] (some ⟨1⟩))
  let g := Idle.settle g 20
  let exBear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let exGiant := (g.objects.find? (fun o => o.zone == .exile && o.name == "Hill Giant")).get!
  g.mayPlay ⟨0⟩ exBear && g.mayPlay ⟨0⟩ exGiant

/-!
## 1888–1889 — Massimo, the Magician
-/

#guard (mbcRuling 1888).comment.contains "only while the granted ability is resolving"
#guard (mbcRuling 1889).comment.contains "ceases to exist the next time state-based actions are performed"

/- Rulings 1888–1889: Massimo exiles a MV 1 instant (`Lightning Bolt`) from
your graveyard when a creature enters and binds that specific exiled card to
the granted combat-damage trigger (`boundStepEnv`). When that creature deals
combat damage, copying and casting the exiled Bolt for free deals 3 damage, or
declining causes the copy to cease to exist! -/
#guard
  let g := addToGraveyard mbcMain lightningBolt ⟨0⟩
  let g := addToHand (withWhiteMana (withBlueMana (withRedMana g ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2) massimoTheMagician ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Massimo, the Magician").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g -- Massimo enters, ETB targets Lightning Bolt in graveyard!
  let boltGy := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let g := mustApply g ⟨0⟩ (.target (.card boltGy.id))
  let g := passBoth g -- Lightning Bolt exiled & Massimo gains combat-damage trigger
  -- Advance to Player 0's next turn so Massimo loses summoning sickness while retaining the granted ability!
  let g := skipTo (mbcNextUpkeep (mbcNextUpkeep g)) .precombatMain 20
  let mass := namedPermanent g "Massimo, the Magician"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[mass.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- 3 combat damage -> player 1 at 17; granted trigger fires!
  let g := passBoth g -- granted trigger resolves -> copy Lightning Bolt offered!
  -- Branch A: decline -> copy ceases to exist (Ruling 1889)
  let gDecl := Idle.settle (mustApply g ⟨0⟩ .decline) 10
  let declNoCopies := !gDecl.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt")
  -- Branch B: cast copy targeting player 1 -> player 1 drops to 14!
  let copyObj := (g.objects.find? (fun o => o.isCopy && o.name == "Lightning Bolt")).get!
  let gCast := mustApply g ⟨0⟩ (.cast copyObj.id)
  let gCast := mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))
  let gCast := Idle.settle gCast 20
  declNoCopies && (gCast.player ⟨1⟩).life == 14

/-!
## 1890 — The Muckslinger Gang
-/

#guard (mbcRuling 1890).comment.contains "until the end of combat step ends"

/- Ruling 1890: Another creature you control gets +3/+3 while not attacking or
blocking, and loses that +3/+3 as soon as it becomes an attacking creature. -/
#guard
  let g := addPermanent mbcMain theMuckslingerGang ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let buffedAtRest := g.power bear == 5 && g.toughness bear == 5
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let unbuffedAttacking := g.power (namedPermanent g "Grizzly Bears") == 2
  buffedAtRest && unbuffedAttacking

/-!
## 1891 — Olag and Miau, New Friends
-/

#guard (mbcRuling 1891).comment.contains "both a Cat and a Zombie counts only once"

/- Ruling 1891: Olag and Miau is BOTH a Zombie and a Cat; when tapped at your
end step, it counts only ONCE (opponent loses 1 life, not 2). -/
#guard
  let g := addPermanent mbcMain olagAndMiauNewFriends ⟨0⟩ ⟨0⟩
  let om := namedPermanent g "Olag and Miau, New Friends"
  let g := g.becomeTapped om
  let g := Idle.settle (skipTo g .end 20) 20
  (g.player ⟨1⟩).life == 19

/-!
## 1892–1893 — Rikala, Homarid King
-/

#guard (mbcRuling 1892).comment.contains "check to see if the tide is high"
#guard (mbcRuling 1893).comment.contains "Rikala's last ability is a mana ability"

/- Rulings 1892–1893: Adding a 4th tide counter outside upkeep does NOT remove
counters; at 3+ tide counters, tapping an Island for mana adds an additional
`{U}` immediately without using the stack; on upkeep when 4+ tide counters are
present, all tide counters are removed. -/
#guard
  let g := addPermanent mbcMain rikalaHomaridKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨0⟩ ⟨0⟩
  let rik := namedPermanent g "Rikala, Homarid King"
  let isl := namedPermanent g "Island"
  -- Put 4 tide counters outside upkeep -> they stay!
  let g := g.recordPutCounters rik.id .tide 4 (byPlayer := some ⟨0⟩)
  let stayedAt4 := (namedPermanent g "Rikala, Homarid King").status.counterCount .tide == 4
  -- Tap Island at 4 tide counters -> adds {U}{U} with empty stack (mana ability, Ruling 1893)
  let gTap := mustApply g ⟨0⟩ (.tapForMana isl.id (.colored .blue))
  let manaAbilityOk := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.get (.colored .blue) == 2
  -- Next upkeep adds 5th counter -> removes ALL tide counters (0 left)!
  let gUp := Idle.settle (mbcNextUpkeep (mbcNextUpkeep g)) 20
  let clearedAtUpkeep := (namedPermanent gUp "Rikala, Homarid King").status.counterCount .tide == 0
  stayedAt4 && manaAbilityOk && clearedAtUpkeep

/-!
## 1894–1896 — Selenia, the Cursed Heart
-/

#guard (mbcRuling 1894).comment.contains "two Selenias, life you gain is multiplied by four"
#guard (mbcRuling 1895).comment.contains "life total will actually become 17"
#guard (mbcRuling 1896).comment.contains "still gain only 1 life since only 1 damage was dealt"

/- Rulings 1894–1896: Selenia doubles life gain (and setting life from 3 to 10
doubles the 7 life gained to 14 -> life total becomes 17!). When Selenia dies,
she creates Selenia's Curse attached to target opponent: a 1/1 lifelink creature
dealing 1 damage makes the cursed opponent lose 2 life while the attacker's
controller gains only 1 life (damage dealt is unchanged)! -/
#guard
  -- Ruling 1895: life 3 -> setLife 10 gains 7*2 = 14 -> 17!
  let gSet := addPermanent mbcMain seleniaTheCursedHeart ⟨0⟩ ⟨0⟩
  let gSet := gSet.setLife ⟨0⟩ 3 "set to 3"
  let gSet := gSet.setLife ⟨0⟩ 10 "set to 10"
  let setLifeDoubledOk := (gSet.player ⟨0⟩).life == 17
  -- Ruling 1896: Selenia dies -> Selenia's Curse attaches to Player 1 -> 1/1 lifelink deals 1 damage!
  let llCr := fromOracle ["Tiny Healer", "{W}", "Creature — Cleric", "1/1", "Lifelink"]
  let g := addPermanent mbcMain seleniaTheCursedHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g llCr ⟨0⟩ ⟨0⟩
  let g := FraCardTests2.stackTriggers (g.destroyPermanent (namedPermanent g "Selenia, the Cursed Heart"))
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g -- Selenia's Curse created attached to player 1!
  let curse := namedPermanent g "Selenia's Curse"
  let curseAttached := curse.attachedToPlayer == some ⟨1⟩
  let healer := namedPermanent g "Tiny Healer"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[healer.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- 1 combat damage dealt: player 1 loses 2 life (18), player 0 gains 1 life (21)!
  setLifeDoubledOk && curseAttached &&
    (g.player ⟨1⟩).life == 18 && (g.player ⟨0⟩).life == 21

/-!
## 1897 — Sifa Grent
-/

#guard (mbcRuling 1897).comment.contains "follow all timing rules for cards played"

/- Ruling 1897: Sifa Grent's -6 exiles top 2 of each opponent's library and lets
you play them without paying their mana costs until end of turn (following land
timing rules). -/
#guard
  let g := enterPermanent mbcMain sifaGrent ⟨0⟩
  let sifa := namedPermanent g "Sifa Grent"
  let g := g.recordPutCounters sifa.id .loyalty 2 (byPlayer := some ⟨0⟩)
  let g := addToLibraryTop (addToLibraryTop g grizzlyBears ⟨1⟩) mountain ⟨1⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate sifa.id 1))
  let exBear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let exMtn := (g.objects.find? (fun o => o.zone == .exile && o.name == "Mountain")).get!
  let g := mustApply g ⟨0⟩ (.playLand exMtn.id)
  let g := passBoth (mustApply g ⟨0⟩ (.cast exBear.id))
  onBattlefield g "Mountain" && onBattlefield g "Grizzly Bears"

/-!
## 1898 — Tresserhorn's Lord, Returned
-/

#guard (mbcRuling 1898).comment.contains "trigger for each of those creatures, including himself"

/- Ruling 1898: When Tresserhorn's Lord enters, if you pay by sacrificing 3
creatures (including Tresserhorn's Lord himself!), paying 3 life, and having
target opponent draw 3 cards, his "Whenever you sacrifice a creature, draw a
card" ability triggers for ALL 3 simultaneously sacrificed creatures including
himself (drawing 3 cards)! -/
#guard
  let g := addPermanent mbcMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana (withBlackMana (withRedMana g ⟨0⟩ 3) ⟨0⟩ 3) ⟨0⟩ 3) tresserhornsLordReturned ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Tresserhorn's Lord, Returned").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB trigger targets opponent
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let h0Before := handSize g ⟨0⟩
  let h1Before := handSize g ⟨1⟩
  let g := passBoth g -- unlessPays prompt opens
  let g := mustApply g ⟨0⟩ .accept -- pays 3 life & target opponent draws 3, then chooses 3 creatures to sac!
  let lord := namedPermanent g "Tresserhorn's Lord, Returned"
  let bear := namedPermanent g "Grizzly Bears"
  let hg := namedPermanent g "Hill Giant"
  let g := mustApply g ⟨0⟩ (.choosePermanents #[lord.id, bear.id, hg.id])
  let g := Idle.settle g 30
  !onBattlefield g "Tresserhorn's Lord, Returned" &&
    (g.player ⟨0⟩).life == 17 &&
    handSize g ⟨1⟩ == h1Before + 3 &&
    handSize g ⟨0⟩ == h0Before + 3

/-!
## 1899–1905 — Tsagan, Raider Warlord (Start your engines! / Max speed, CR 702.179)
-/

#guard (mbcRuling 1899).comment.contains "Alchemy card"
#guard (mbcRuling 1900).comment.contains "state-based action as soon as you control a permanent with the ability"
#guard (mbcRuling 1901).comment.contains "losing control of permanents with start your engines! doesn't affect your speed"
#guard (mbcRuling 1902).comment.contains "tracks their speed (or lack thereof) separately"
#guard (mbcRuling 1903).comment.contains "their speed is considered 0"
#guard (mbcRuling 1904).comment.contains "if their speed is 4"
#guard (mbcRuling 1905).comment.contains "As long as you have max speed, this object has"

/- Rulings 1899–1905: Start your engines! sets speed to 1 as a state-based
action (not a trigger) only for its controller; losing Tsagan keeps your speed;
when an opponent loses life during your turn, the inherent trigger increases
your speed by 1 (once per turn); at speed 4 (max speed), Tsagan has deathtouch
and other creatures you control have first strike! -/
#guard
  let startsNoSpeed := (mbcMain.player ⟨0⟩).speed == none && (mbcMain.player ⟨1⟩).speed == none
  let g := addPermanent mbcMain tsaganRaiderWarlord ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.checkSBA
  let sbaSet1 := (g.player ⟨0⟩).speed == some 1 && (g.player ⟨1⟩).speed == none &&
    !g.hasDeathtouch (namedPermanent g "Tsagan, Raider Warlord") &&
    !g.hasFirstStrike (namedPermanent g "Grizzly Bears")
  -- Opponent loses life during player 0's turn -> inherent trigger increases speed to 2 (only once this turn!)
  let g := Idle.settle (g.loseLife ⟨1⟩ 1) 10
  let speed2 := (g.player ⟨0⟩).speed == some 2
  let g := Idle.settle (g.loseLife ⟨1⟩ 1) 10
  let stillSpeed2SameTurn := (g.player ⟨0⟩).speed == some 2
  -- Reach speed 4 (max speed): Tsagan has deathtouch and Grizzly Bears has first strike!
  let g4 := g.record (GameEvent.speedSet g.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedGrants := g4.hasDeathtouch (namedPermanent g4 "Tsagan, Raider Warlord") &&
    g4.hasFirstStrike (namedPermanent g4 "Grizzly Bears")
  -- Ruling 1901: removing Tsagan doesn't change player 0's speed!
  let gGone := (g4.moveToOwnerGraveyard (namedPermanent g4 "Tsagan, Raider Warlord") "removed").checkSBA
  let speedKept := (gGone.player ⟨0⟩).speed == some 4
  startsNoSpeed && sbaSet1 && speed2 && stillSpeed2SameTurn && maxSpeedGrants && speedKept

/-!
## 1906–1908 — Uugguu, the Omniplasm
-/

#guard (mbcRuling 1906).comment.contains "copy exactly what was printed on the original creature"
#guard (mbcRuling 1907).comment.contains "whatever that permanent copied"
#guard (mbcRuling 1908).comment.contains "Any \"When this creature enters\" abilities"

/- Rulings 1906–1908: When another nontoken Ooze dies, Uugguu creates two
nonlegendary 2/2 token copies of it, triggering their ETB abilities! -/
#guard
  let legOoze := fromOracle ["Slime King", "{3}{G}", "Legendary Creature — Ooze", "5/5",
    "When Slime King enters, you gain 2 life."]
  let g := addPermanent mbcMain uugguuTheOmniplasm ⟨0⟩ ⟨0⟩
  let g := addPermanent g legOoze ⟨0⟩ ⟨0⟩
  let lifeBefore := (g.player ⟨0⟩).life
  let g := Idle.settle (g.destroyPermanent (namedPermanent g "Slime King")) 30
  let copies := (g.permanentsOf ⟨0⟩).filter (fun o => o.name == "Slime King" && o.printed.isToken)
  copies.size == 2 &&
    copies.all (fun c => g.power c == 2 && g.toughness c == 2 && !g.treatedAsLegendary c) &&
    (g.player ⟨0⟩).life == lifeBefore + 4

/-!
## 1909–1911 — Venser, Visionary Traveler
-/

#guard (mbcRuling 1909).comment.contains "cast from zones other than your hand"
#guard (mbcRuling 1910).comment.contains "even if Venser is no longer on the battlefield"
#guard (mbcRuling 1911).comment.contains "abilities won't trigger that turn"

/- Rulings 1909–1911: Venser's +1 exiles a creature and returns it at end step
(even if Venser leaves the battlefield!); returning without being cast from hand
gets two +1/+1 counters if Venser is still around, and an end-step trigger on
the returned permanent won't trigger that same end step! -/
#guard
  let endStepBear := fromOracle ["Dusk Bear", "{1}{G}", "Creature — Bear", "2/2",
    "At the beginning of your end step, you gain 5 life."]
  let g := enterPermanent mbcMain venserVisionaryTraveler ⟨0⟩
  let g := addPermanent g endStepBear ⟨0⟩ ⟨0⟩
  let venser := namedPermanent g "Venser, Visionary Traveler"
  let bear := namedPermanent g "Dusk Bear"
  let g := mustApply g ⟨0⟩ (.activate venser.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := passBoth g -- Dusk Bear exiled until next end step
  -- Leave Venser on battlefield -> Dusk Bear returns with +2/+2 counters, and Dusk Bear's own end-step trigger does NOT fire!
  let gWithVenser := Idle.settle (skipTo g .end 20) 20
  let returnedWithCounters := onBattlefield gWithVenser "Dusk Bear" &&
    (namedPermanent gWithVenser "Dusk Bear").status.plusOnePlusOne == 2 &&
    (gWithVenser.player ⟨0⟩).life == 20
  -- Ruling 1910: even if Venser leaves before end step, Dusk Bear still returns!
  let gNoVenser := g.moveToOwnerGraveyard (namedPermanent g "Venser, Visionary Traveler") "removed"
  let gNoVenser := Idle.settle (skipTo gNoVenser .end 20) 20
  let returnedWithoutVenser := onBattlefield gNoVenser "Dusk Bear"
  returnedWithCounters && returnedWithoutVenser

/-!
## 1912 — Whtz, the Bibliophile
-/

#guard (mbcRuling 1912).comment.contains "don't have a maximum deck size"

/- Ruling 1912: Whtz's activated ability draws a card and gains 1 life (costing
{3} normally when starting deck < 200 cards). -/
#guard
  let g := addPermanent mbcMain whtzTheBibliophile ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 3
  let hBefore := handSize g ⟨0⟩
  let whtz := namedPermanent g "Whtz, the Bibliophile"
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.activate whtz.id 0)) ⟨0⟩ .pay)
  handSize g ⟨0⟩ == hBefore + 1 && (g.player ⟨0⟩).life == 21

/-!
## 1913–1915 — The Everforger
-/

#guard (mbcRuling 1913).comment.contains "resolve before the spell that caused it to trigger"
#guard (mbcRuling 1914).comment.contains "can't choose to pay any additional costs for a copied spell"
#guard (mbcRuling 1915).comment.contains "token isn't \"created\""

/- Rulings 1913–1915: The Everforger's trigger copies an Equipment spell before
the original resolves (even if the original is countered), and the copy resolves
as a token! -/
#guard
  let g := addPermanent mbcMain theEverforger ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana g ⟨0⟩ 2) swiftfootBoots ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Swiftfoot Boots").id)
  let g := mustApply g ⟨0⟩ .pay
  let origId := (g.stack.find? (fun e => (g.object! e.objectId).name == "Swiftfoot Boots")).get!.objectId
  let g := passBoth g -- Everforger trigger resolves -> accept copy
  let g := mustApply g ⟨0⟩ .accept
  let g := g.counterStackSpell origId -- counter original; copy still resolves as a token!
  let g := Idle.settle g 20
  let boots := (g.permanentsOf ⟨0⟩).filter (·.name == "Swiftfoot Boots")
  boots.size == 1 && boots[0]!.printed.isToken

/-!
## 1916 — Valko Indorian
-/

#guard (mbcRuling 1916).comment.contains "Phyrexian creature type"

/- Ruling 1916: Valko grants menace and lifelink to Phyrexian creatures you
control (and not non-Phyrexians). -/
#guard
  let phyr := fromOracle ["Phyrexian Knight", "{1}{B}", "Creature — Phyrexian Knight", "2/2"]
  let g := addPermanent mbcMain valkoIndorian ⟨0⟩ ⟨0⟩
  let g := addPermanent g phyr ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let pk := namedPermanent g "Phyrexian Knight"
  let bear := namedPermanent g "Grizzly Bears"
  g.hasMenace pk && g.hasLifelink pk && !g.hasMenace bear && !g.hasLifelink bear

/-!
## 1917 — Dust to Dust
-/

#guard (mbcRuling 1917).comment.contains "other target is still affected"

/- Ruling 1917: Dust to Dust exiles two target artifacts; if one becomes illegal
before resolution, the other target is still exiled! -/
#guard
  let g := addPermanent mbcMain mindStone ⟨1⟩ ⟨1⟩
  let g := addPermanent g thoughtVessel ⟨1⟩ ⟨1⟩
  let g := addToHand (withWhiteMana g ⟨0⟩ 3) dustToDust ⟨0⟩
  let ms := namedPermanent g "Mind Stone"
  let tv := namedPermanent g "Thought Vessel"
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Dust to Dust").id)
  let g := mustApply g ⟨0⟩ (.targets #[.permanent ms.id, .permanent tv.id])
  let g := mustApply g ⟨0⟩ .pay
  -- Remove Mind Stone before resolution; Thought Vessel is still exiled!
  let g := g.moveToOwnerGraveyard (namedPermanent g "Mind Stone") "removed"
  let g := passBoth g
  !onBattlefield g "Thought Vessel" && inExile g "Thought Vessel"

/-!
## 1918–1922 — Chaos Warp
-/

#guard (mbcRuling 1918).comment.contains "owner of a token"
#guard (mbcRuling 1919).comment.contains "won't resolve and none of its effects will occur"
#guard (mbcRuling 1920).comment.contains "artifact, creature, enchantment, land, or planeswalker"
#guard (mbcRuling 1921).comment.contains "Aura with nothing to enchant"
#guard (mbcRuling 1922).comment.contains "remains on top of that library"

/- Rulings 1918–1922: Chaos Warp shuffles target permanent into owner's library
and reveals top card: permanent card enters battlefield, nonpermanent card
(`Lightning Bolt`) stays on top of library, illegal target prevents shuffle and
reveal, and shuffling a token still reveals the top card! -/
#guard
  -- 1. Illegal target: library untouched (Ruling 1919)
  let gIll := addPermanent mbcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gIll := addToHand (withRedMana gIll ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gIll := mustApply gIll ⟨0⟩ (.cast (handCardNamed gIll ⟨0⟩ "Chaos Warp").id)
  let gIll := mustApply gIll ⟨0⟩ (.target (.permanent (namedPermanent gIll "Grizzly Bears").id))
  let gIll := mustApply gIll ⟨0⟩ .pay
  let libBefore := (gIll.player ⟨1⟩).library
  let gIll := gIll.moveToOwnerGraveyard (namedPermanent gIll "Grizzly Bears") "removed"
  let gIll := passBoth gIll
  let illOk := (gIll.player ⟨1⟩).library == libBefore
  -- 2. Nonpermanent (only Lightning Bolt in library): stays on top (Ruling 1922)
  let gNonPerm := addPermanent mbcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gNonPerm := { gNonPerm with players := gNonPerm.players.set! 1 { gNonPerm.player ⟨1⟩ with library := #[] } }
  let gNonPerm := addToLibraryTop gNonPerm lightningBolt ⟨1⟩
  -- Target a token (ceases to exist in library, leaving ONLY Lightning Bolt on top!) (Rulings 1918 & 1922)
  let (gNonPerm, tok) := gNonPerm.createOneToken ⟨1⟩ foodToken
  let gNonPerm := addToHand (withRedMana gNonPerm ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gNonPerm := mustApply gNonPerm ⟨0⟩ (.cast (handCardNamed gNonPerm ⟨0⟩ "Chaos Warp").id)
  let gNonPerm := mustApply gNonPerm ⟨0⟩ (.target (.permanent tok.id))
  let gNonPerm := passBoth (mustApply gNonPerm ⟨0⟩ .pay)
  let nonPermStaysOnTop := (gNonPerm.player ⟨1⟩).library.back?.any (fun id => (gNonPerm.object! id).name == "Lightning Bolt")
  -- 3. Permanent card (only Hill Giant in library): put onto battlefield! (Ruling 1920)
  let gPerm := { mbcMain with players := mbcMain.players.set! 1 { mbcMain.player ⟨1⟩ with library := #[] } }
  let gPerm := addToLibraryTop gPerm hillGiant ⟨1⟩
  let (gPerm, tok2) := gPerm.createOneToken ⟨1⟩ foodToken
  let gPerm := addToHand (withRedMana gPerm ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gPerm := mustApply gPerm ⟨0⟩ (.cast (handCardNamed gPerm ⟨0⟩ "Chaos Warp").id)
  let gPerm := mustApply gPerm ⟨0⟩ (.target (.permanent tok2.id))
  let gPerm := passBoth (mustApply gPerm ⟨0⟩ .pay)
  let permEntered := onBattlefield gPerm "Hill Giant"
  illOk && nonPermStaysOnTop && permEntered

/-!
## 1923 — Jeweled Amulet
-/

#guard (mbcRuling 1923).comment.contains "second ability will produce no mana"

/- Ruling 1923: Jeweled Amulet's first ability puts a charge counter and notes
the type of mana spent (e.g. `{R}`); its second ability taps, removes a charge
counter, and adds `{R}`. If a charge counter is placed on Jeweled Amulet without
ever activating its first ability, its second ability can still be activated
(removing the charge counter and tapping) and produces 0 mana! -/
#guard
  -- Normal cycle: pay {R} -> notes {R} -> second ability adds {R}
  let g := addPermanent mbcMain jeweledAmulet ⟨0⟩ ⟨0⟩
  let am := namedPermanent g "Jeweled Amulet"
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate am.id 0)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  let notedRed := (namedPermanent g "Jeweled Amulet").status.charge == 1 &&
    (namedPermanent g "Jeweled Amulet").status.notedManaType == some (.colored .red)
  let g := g.untapPermanent (namedPermanent g "Jeweled Amulet")
  let g := mustApply g ⟨0⟩ (.tapForMana am.id (.colored .red))
  let addedRed := (namedPermanent g "Jeweled Amulet").status.charge == 0 &&
    (g.player ⟨0⟩).manaPool.get (.colored .red) == 1
  -- Ruling 1923: external charge counter with NO noted mana type -> activates cleanly, adds 0 mana!
  let g0 := addPermanent mbcMain jeweledAmulet ⟨0⟩ ⟨0⟩
  let am0 := namedPermanent g0 "Jeweled Amulet"
  let g0 := g0.recordPutCounters am0.id .charge 1 (byPlayer := some ⟨0⟩)
  let g0 := mustApply g0 ⟨0⟩ (.activateManaAbility am0.id 0 #[] #[])
  let zeroManaOk := (namedPermanent g0 "Jeweled Amulet").status.charge == 0 &&
    (namedPermanent g0 "Jeweled Amulet").status.tapped &&
    (g0.player ⟨0⟩).manaPool.total == 0
  notedRed && addedRed && zeroManaOk

end Mtg.Engine.MbcRulingTests
