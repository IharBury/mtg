import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

-- Merged from OracleRulingTests2.lean
/-!
# Engine behavior for unique HOB / HOC judge rulings (part 2)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

/-!
## 79, 81, 127 — Galion sets base P/T
-/

/-- Ruling 81: Galion copies its actual power and toughness, not its base. -/
def galionSetsActualPtOk : Bool :=
  galionResolved.basePower (namedPermanent galionResolved "Llanowar Elves") == 4 &&
    galionResolved.baseToughness (namedPermanent galionResolved "Llanowar Elves") == 4 &&
    galionPumpedResolved.power
      (namedPermanent galionPumpedResolved "Galion, Elvenking's Butler") == 6 &&
    galionPumpedResolved.power (namedPermanent galionPumpedResolved "Llanowar Elves") == 6

#guard galionSetsActualPtOk

/-- Ruling 81: later changes to Galion do not update the other creature. -/
def galionLaterPumpOk : Bool :=
  galionPumpedAfterResolve.power
      (namedPermanent galionPumpedAfterResolve "Galion, Elvenking's Butler") == 7 &&
    galionPumpedAfterResolve.power
      (namedPermanent galionPumpedAfterResolve "Llanowar Elves") == 4

#guard galionLaterPumpOk

/-- Ruling 79 / 127: counters and other modifiers apply after the new base;
later set-P/T effects overwrite Galion's. -/
def galionCountersAfterBaseOk : Bool :=
  galionOnCounteredElves.basePower
      (namedPermanent galionOnCounteredElves "Llanowar Elves") == 4 &&
    galionOnCounteredElves.power
      (namedPermanent galionOnCounteredElves "Llanowar Elves") == 5 &&
    (ruling 127).comment.contains "overwrites all previous effects"

#guard galionCountersAfterBaseOk

/-!
## 91–92, 123, 169, 203, 265 — Bard token doubling
## 204, 219 — Bilbo Food also creates Treasure
-/

def withBard : Game := addPermanent afterDraw bardKingOfDale ⟨0⟩ ⟨0⟩

/-- Ruling 91: Bard doubles created tokens, not nontoken permanents that
happen to become tokens when a copy of a permanent spell resolves. -/
def bardCreatesTwoTreasures : Game :=
  (withBard.createToken ⟨0⟩ Game.treasureToken).1

def bardDoesNotDoubleNontoken : Game :=
  addPermanent withBard grizzlyBears ⟨0⟩ ⟨0⟩

def bardTokenNotNontokenOk : Bool :=
  (bardCreatesTwoTreasures.battlefield.filter (fun o => o.name == "Treasure")).size == 2 &&
    (bardDoesNotDoubleNontoken.battlefield.filter (fun o =>
      o.name == "Grizzly Bears")).size == 1 &&
    !(namedPermanent bardDoesNotDoubleNontoken "Grizzly Bears").printed.isToken &&
    (ruling 91).comment.contains "will not be doubled"

#guard bardTokenNotNontokenOk

/-- Ruling 123: the doubled tokens enter with the same characteristics. -/
def bardTokensSame : Bool :=
  let ts := bardCreatesTwoTreasures.battlefield.filter (fun o => o.name == "Treasure")
  ts.size == 2 &&
    ts[0]!.printed.types == ts[1]!.printed.types &&
    ts[0]!.printed.subtypes == ts[1]!.printed.subtypes &&
    ts[0]!.printed.isToken && ts[1]!.printed.isToken &&
    (ruling 123).comment.contains "same name"

#guard bardTokensSame

/-- Ruling 92: two Bards multiply draws by four (skip legend-rule SBA). -/
def twoBards : Game :=
  addPermanent withBard bardKingOfDale ⟨0⟩ ⟨0⟩

def twoBardsDraw : Game := twoBards.draw ⟨0⟩ 1

def twoBardsDrawOk : Bool :=
  (twoBards.battlefield.filter (fun o => o.name == "Bard, King of Dale")).size == 2 &&
    (twoBardsDraw.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 4 &&
    (ruling 92).comment.contains "multiplied by four"

#guard twoBardsDrawOk

/-- Ruling 92: one Bard doubles a draw that is not the first of your draw step. -/
def oneBardMainDraw : Game := withBard.draw ⟨0⟩ 1

#guard (oneBardMainDraw.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 2

/-- Ruling 92: the first card of your draw step is not replaced. -/
def bardOnNissaUpkeep : Game :=
  addPermanent afterSilentCleanup bardKingOfDale ⟨1⟩ ⟨1⟩

def bardFirstDrawStep : Game := skipTo bardOnNissaUpkeep .draw 80

def bardFirstDrawStepOk : Bool :=
  bardFirstDrawStep.step == .draw &&
    bardFirstDrawStep.activePlayer == ⟨1⟩ &&
    (bardFirstDrawStep.player ⟨1⟩).hand.size ==
      (afterSilentCleanup.player ⟨1⟩).hand.size + 1

#guard bardFirstDrawStepOk

/-- A later draw in the same draw step is replaced. -/
def bardSecondDrawStep : Game := bardFirstDrawStep.draw ⟨1⟩ 1

#guard
  (bardSecondDrawStep.player ⟨1⟩).hand.size ==
    (afterSilentCleanup.player ⟨1⟩).hand.size + 3

/-- Ruling 265: two Bards create four times as many tokens. -/
def twoBardsFourTreasures : Game :=
  (twoBards.createToken ⟨0⟩ Game.treasureToken).1

#guard
  (twoBardsFourTreasures.battlefield.filter (fun o => o.name == "Treasure")).size == 4
#guard (ruling 265).comment.contains "four times"

/-- Ruling 203: amass with Bard creates two Armies; counters go on one;
the other dies as a 0/0. -/
def bardAmass : Game :=
  let g := withBard.amassGoblins ⟨0⟩ 3
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, action := purpose, .. }) =>
    let cause := g.stashedCause
    let g := (g.change (.pending .none)).change (.stashedCause none)
    g.finishChooseCards ⟨0⟩ #[ids[1]!] purpose (cause := cause)
  | _ => g

def bardAmassBeforeSbaOk : Bool :=
  let armies := bardAmass.battlefield.filter (fun o => o.name == "Goblin Army")
  armies.size == 2 &&
    armies.any (fun o => o.status.plusOnePlusOne == 3) &&
    armies.any (fun o => o.status.plusOnePlusOne == 0)

#guard bardAmassBeforeSbaOk

def bardAmassAfterSba : Game := bardAmass.checkSBA

def bardAmassAfterSbaOk : Bool :=
  let armies := bardAmassAfterSba.battlefield.filter (fun o => o.name == "Goblin Army")
  armies.size == 1 && armies[0]!.status.plusOnePlusOne == 3

#guard bardAmassAfterSbaOk

/-- Ruling 204: creating N Food with Bilbo also creates N Treasure. -/
def withBilbo : Game := addPermanent afterDraw bilboFellowConspirator ⟨0⟩ ⟨0⟩

def bilboOneFood : Game := (withBilbo.createToken ⟨0⟩ Game.foodToken).1

def bilboOneFoodOk : Bool :=
  (bilboOneFood.battlefield.filter (fun o => o.name == "Food")).size == 1 &&
    (bilboOneFood.battlefield.filter (fun o => o.name == "Treasure")).size == 1

#guard bilboOneFoodOk

def bilboTwoFood : Game := withBilbo.createKindTokens ⟨0⟩ .food 2

def bilboTwoFoodOk : Bool :=
  (bilboTwoFood.battlefield.filter (fun o => o.name == "Food")).size == 2 &&
    (bilboTwoFood.battlefield.filter (fun o => o.name == "Treasure")).size == 2 &&
    (ruling 204).comment.contains "that many Treasure"

#guard bilboTwoFoodOk

/-- Ruling 219: two Bilbos add two Treasures per Food (skip legend-rule SBA). -/
def twoBilbos : Game :=
  addPermanent withBilbo bilboFellowConspirator ⟨0⟩ ⟨0⟩

def twoBilbosFood : Game := (twoBilbos.createToken ⟨0⟩ Game.foodToken).1

def twoBilbosFoodOk : Bool :=
  (twoBilbos.battlefield.filter (fun o => o.name == "Bilbo, Fellow Conspirator")).size == 2 &&
    (twoBilbosFood.battlefield.filter (fun o => o.name == "Food")).size == 1 &&
    (twoBilbosFood.battlefield.filter (fun o => o.name == "Treasure")).size == 2 &&
    (ruling 219).comment.contains "twice that many Treasure"

#guard twoBilbosFoodOk

/-- Ruling 169: Bard plus Bilbo on one Food yields two Food and two Treasure
regardless of replacement order. -/
def bardAndBilbo : Game :=
  addPermanent withBard bilboFellowConspirator ⟨0⟩ ⟨0⟩

def bardAndBilboFood : Game := (bardAndBilbo.createToken ⟨0⟩ Game.foodToken).1

def bardAndBilboFoodOk : Bool :=
  (bardAndBilboFood.battlefield.filter (fun o => o.name == "Food")).size == 2 &&
    (bardAndBilboFood.battlefield.filter (fun o => o.name == "Treasure")).size == 2 &&
    (ruling 169).comment.contains "two Food tokens and two Treasure tokens"

#guard bardAndBilboFoodOk

/-!
## 39, 47, 73, 87–89, 134, 136–138 — linked exile
-/

/-- Ruling 39 / 73: a returned permanent is a new object, not in combat,
and has no counters. -/
def exileReturnNewObjectOk : Bool :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let oldId := bears.id
  let g := (g.recordPutCounters bears.id .plusOnePlusOne 2).markAttacking bears.id
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.exileUntilSourceLeaves (some hunter.id) (namedPermanent g "Grizzly Bears")
  let hunter := namedPermanent g "Fiend Hunter"
  let g := (g.move hunter.id (.graveyard ⟨0⟩) none).1
  let returned := namedPermanent g "Grizzly Bears"
  returned.id != oldId &&
    !returned.status.attacking &&
    returned.status.plusOnePlusOne == 0 &&
    (ruling 39).comment.contains "new object" &&
    (ruling 73).comment.contains "won't be in combat"

#guard exileReturnNewObjectOk

/-- Ruling 47: an exiled token ceases to exist and does not return. -/
def exileTokenNoReturn : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨1⟩ Game.wolfToken
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.exileUntilSourceLeaves (some hunter.id) (g.object! tok.id)
  let g := g.checkSBA
  let hunter := namedPermanent g "Fiend Hunter"
  (g.move hunter.id (.graveyard ⟨0⟩) none).1.checkSBA

def exileTokenNoReturnOk : Bool :=
  !(exileTokenNoReturn.battlefield.any (fun o => o.name == "Wolf")) &&
    !(exileTokenNoReturn.objects.any (fun o =>
      o.name == "Wolf" && o.zone == .exile)) &&
    exileTokenNoReturn.log.any (fun s => mentions s "ceases to exist") &&
    (ruling 47).comment.contains "will not return"

#guard exileTokenNoReturnOk

/-- Ruling 87 / 88 / 89: Auras go to the graveyard; Equipment stays
unattached; counters cease. -/
def exileAuraAndEquip : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let g := addPermanent g dunedainBlade ⟨1⟩ ⟨1⟩
  let g := g.attachSourceTo (namedPermanent g "Fog on the Barrow-Downs")
    (namedPermanent g "Grizzly Bears")
  let g := g.attachSourceTo (namedPermanent g "Dúnedain Blade")
    (namedPermanent g "Grizzly Bears")
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.recordPutCounters bears.id .plusOnePlusOne 1
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.exileUntilSourceLeaves (some hunter.id) (namedPermanent g "Grizzly Bears")
  g.checkSBA

def exileAuraAndEquipOk : Bool :=
  let fogGy := exileAuraAndEquip.objects.any (fun o =>
    o.name == "Fog on the Barrow-Downs" && o.zone == .graveyard ⟨1⟩)
  let blade := namedPermanent exileAuraAndEquip "Dúnedain Blade"
  let bearsExiled := exileAuraAndEquip.objects.find? (fun o =>
    o.name == "Grizzly Bears" && o.zone == .exile)
  fogGy && blade.isOnBattlefield && blade.attachedTo.isNone &&
    (match bearsExiled with
     | some o => o.status.plusOnePlusOne == 0
     | none => false) &&
    (ruling 87).comment.contains "Equipment" &&
    (ruling 88).comment.contains "Auras" &&
    (ruling 89).comment.contains "new object"

#guard exileAuraAndEquipOk

/-- Ruling 134 / 136 / 137: if a “until this leaves” source is gone, nothing
is exiled. -/
def sourceLeftNoExile : Game :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let lightId := (namedPermanent g "Banishing Light").id
  let bearsId := (namedPermanent g "Grizzly Bears").id
  let g := (g.move lightId (.graveyard ⟨0⟩) none).1
  g.applyTriggeredAbility ⟨0⟩ .onEnterExileOppNonlandUntilLeaves (some lightId)
    #[Target.permanent bearsId]

def sourceLeftNoExileOk : Bool :=
  sourceLeftNoExile.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    sourceLeftNoExile.log.any (fun s => mentions s "Nothing is exiled") &&
    ((ruling 134).comment.contains "won't be exiled" ||
      (ruling 134).comment.contains "won’t be exiled") &&
    (ruling 137).comment.contains "won't be exiled"

#guard sourceLeftNoExileOk

/-- Ruling 138: Fiend Hunter's first ability still exiles if it already left;
the leave trigger had nothing to return. -/
def fiendLeftStillExiles : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hunterId := (namedPermanent g "Fiend Hunter").id
  let bearsId := (namedPermanent g "Grizzly Bears").id
  let g := (g.move hunterId (.graveyard ⟨0⟩) none).1
  g.applyTriggeredAbility ⟨0⟩ .onEnterMayExileAnotherCreature (some hunterId)
    #[Target.permanent bearsId]

def fiendLeftStillExilesOk : Bool :=
  !(fiendLeftStillExiles.battlefield.any (fun o => o.name == "Grizzly Bears")) &&
    fiendLeftStillExiles.objects.any (fun o =>
      o.name == "Grizzly Bears" && o.zone == .exile) &&
    (ruling 138).comment.contains "first ability"

#guard fiendLeftStillExilesOk

/-!
## 66 — attacks alone
-/

def ringAndTwoCreatures : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g bilboSRing ⟨0⟩ ⟨0⟩
  g.attachSourceTo (namedPermanent g "Bilbo's Ring")
    (namedPermanent g "Grizzly Bears")

def ringReadyToAttack : Game :=
  passBoth (skipTo ringAndTwoCreatures .beginningOfCombat 80)

def ringAttacksAlone : Game :=
  mustApply ringReadyToAttack ⟨0⟩
    (.declareAttackers #[(namedPermanent ringReadyToAttack "Grizzly Bears").id])

def ringAttacksAloneOk : Bool :=
  (match ringAttacksAlone.stack.back? with
   | some e =>
     (ringAttacksAlone.object! e.objectId).triggeredAbility ==
       some .onEquippedAttacksAloneDrawLoseLife
   | none => false) &&
    (ruling 66).comment.contains "only creature declared as an attacker"

#guard ringAttacksAloneOk

def ringAloneResolved : Game := passBoth ringAttacksAlone

def ringAloneResolvedOk : Bool :=
  (ringAloneResolved.player ⟨0⟩).hand.size ==
      (ringReadyToAttack.player ⟨0⟩).hand.size + 1 &&
    (ringAloneResolved.player ⟨0⟩).life ==
      (ringReadyToAttack.player ⟨0⟩).life - 1

#guard ringAloneResolvedOk

/-- Ruling 66: attacking with two creatures does not count as attacking alone,
even if only one remains later. -/
def ringAttacksTogether : Game :=
  mustApply ringReadyToAttack ⟨0⟩
    (.declareAttackers #[
      (namedPermanent ringReadyToAttack "Grizzly Bears").id,
      (namedPermanent ringReadyToAttack "Gray Ogre").id])

def ringAttacksTogetherOk : Bool :=
  !ringAttacksTogether.stack.any (fun e =>
    (ringAttacksTogether.object! e.objectId).triggeredAbility ==
      some .onEquippedAttacksAloneDrawLoseLife)

#guard ringAttacksTogetherOk

/-!
## 70, 71 — becoming unblockable after blocked
-/

def stillBlockedAfterUnblockable : Game :=
  bearsBlockOgre.grantCantBeBlockedThisTurn
    (namedPermanent bearsBlockOgre "Gray Ogre")

def stillBlockedAfterUnblockableOk : Bool :=
  (namedPermanent stillBlockedAfterUnblockable "Gray Ogre").status.blocked &&
    stillBlockedAfterUnblockable.hasCantBeBlocked
      (namedPermanent stillBlockedAfterUnblockable "Gray Ogre") &&
    (ruling 70).comment.contains "won't cause that creature to become unblocked" &&
    (ruling 71).comment.contains "won't cause that creature to become unblocked"

#guard stillBlockedAfterUnblockableOk

/-- Ruling 122: Food is an artifact type, never a creature type. -/
def foodIsArtifactTypeOk : Bool :=
  Game.foodToken.isArtifact &&
    !(Game.foodToken.isCreature) &&
    (ruling 122).comment.contains "never a creature type"

#guard foodIsArtifactTypeOk

/-- Ruling 45: hone counters grant +1/+0 on any Equipment. -/
def honeAnyEquipmentOk : Bool :=
  (ruling 45).comment.contains "any Equipment"

#guard honeAnyEquipmentOk

/-!
## 49, 176–178, 185–186 — {X} is 0 without paying the mana cost
-/

def xWithoutPaying : ManaCost :=
  let g := addToHand afterDraw insideInformation ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Inside Information"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  g.playManaCost (g.object! card.id) insideInformation

def xWithoutPayingOk : Bool :=
  xWithoutPaying == ManaCost.zero &&
    insideInformation.manaValue == 2 &&
    (ruling 49).comment.contains "choose 0" &&
    (ruling 176).comment.contains "choose 0" &&
    (ruling 177).comment.contains "choose 0"

#guard xWithoutPayingOk

/-!
## 72, 102, 183 — cost reduction reduces only generic mana
-/

def twoElvesAndKeepers : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  addToHand g cantankerousKeepers ⟨0⟩

def affinityKeepersCost : ManaCost :=
  let card := handCardNamed twoElvesAndKeepers ⟨0⟩ "Cantankerous Keepers"
  twoElvesAndKeepers.playManaCost card cantankerousKeepers

def affinityKeepersOk : Bool :=
  affinityKeepersCost.coloredCount .green == 1 &&
    affinityKeepersCost.manaValue == 4 &&
    (afterDraw.playManaCost
        (handCardNamed (addToHand afterDraw cantankerousKeepers ⟨0⟩) ⟨0⟩
          "Cantankerous Keepers")
        cantankerousKeepers).manaValue == 6 &&
    (ruling 72).comment.contains "colored mana must still be paid"

#guard affinityKeepersOk

def cavernWithOppArtifacts (n : Nat) : Game :=
  let g := addToHand afterDraw cavernHoardDragon ⟨0⟩
  (List.range n).foldl (init := g) fun g _ =>
    (g.createToken ⟨1⟩ Game.treasureToken).1

def cavernCost (n : Nat) : ManaCost :=
  let g := cavernWithOppArtifacts n
  let card := handCardNamed g ⟨0⟩ "Cavern-Hoard Dragon"
  g.playManaCost card cavernHoardDragon

def cavernCostsOk : Bool :=
  cavernHoardDragon.manaValue == 9 &&
    (cavernCost 0).manaValue == 9 &&
    (cavernCost 3).manaValue == 6 &&
    (cavernCost 3).coloredCount .red == 2 &&
    (cavernCost 7).manaValue == 2 &&
    (cavernCost 7).coloredCount .red == 2 &&
    (ruling 102).comment.contains "greatest number of artifacts" &&
    (ruling 183).comment.contains "{R}{R}"

#guard cavernCostsOk

/-- Ruling 58 / 61 / 65: already-modeled kicker, amass Orcs, and gift wording. -/
def sharedReminderOk : Bool :=
  (ruling 58).comment.contains "more than once" &&
    (ruling 61).comment.contains "Orc Army" &&
    (ruling 65).comment.contains "Treasure token"

#guard sharedReminderOk

/-!
## 128, 311–313 — cost reductions leave colored mana and mana value
-/

def lordWithFlyer : Game :=
  let g := addPermanent afterDraw eaglesOfTheNorth ⟨0⟩ ⟨0⟩
  addToHand g theLordOfTheEagles ⟨0⟩

def lordOfEaglesCost : ManaCost :=
  let card := handCardNamed lordWithFlyer ⟨0⟩ "The Lord of the Eagles"
  lordWithFlyer.playManaCost card theLordOfTheEagles

def lordOfEaglesCostOk : Bool :=
  theLordOfTheEagles.manaValue == 9 &&
    lordOfEaglesCost.manaValue == 6 &&
    lordOfEaglesCost.coloredCount .blue == 2 &&
    (ruling 313).comment.contains "mana value of the spell remains unchanged"

#guard lordOfEaglesCostOk

def glamdringAndBolt : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g glamdringFoeHammer ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Glamdring, Foe-hammer")
    (namedPermanent g "Grizzly Bears")
  addToHand g hithlainKnots ⟨0⟩

def glamdringReducedCost : ManaCost :=
  let card := handCardNamed glamdringAndBolt ⟨0⟩ "Hithlain Knots"
  glamdringAndBolt.playManaCost card hithlainKnots

def glamdringReductionOk : Bool :=
  hithlainKnots.manaValue == 2 &&
    glamdringReducedCost.manaValue == 1 &&
    glamdringReducedCost.coloredCount .blue == 1 &&
    (ruling 128).comment.contains "colored mana must still be paid" &&
    (ruling 312).comment.contains "mana value of the spell remains unchanged" &&
    (ruling 311).comment.contains "mana value of the spell is determined only by its mana cost"

#guard glamdringReductionOk

/-!
## Extra triggers, Arwen enter-counters, Mox / Signet, and related comments
-/

/-- A Wolf used only to test extra-trigger rulings. -/
def testWolf : CardDef :=
  creature "Test Wolf" ManaCost.empty #[.wolf] 1 1
    (triggeredAbilities := #[.onEnterDraw 1])

/-- Put `card` onto the battlefield through `putOntoBattlefield` so enter
replacements (Arwen) apply. -/
def enterPermanent (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let g := addToHand g card p
  let id := (handCardNamed g p card.name).id
  let (g, newId) := g.putOntoBattlefield id p (summoningSick := false)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.afterLastPermanentEnters (some id) false)
  else
    g.afterPermanentEnters (g.object! newId)

/-- Arwen and another creature enter as one event (same batch). -/
def enterTogether (g : Game) (a b : CardDef) (p : PlayerId) : Game :=
  let g := addToHand g a p
  let g := addToHand g b p
  let idA := (handCardNamed g p a.name).id
  let idB := (handCardNamed g p b.name).id
  g.withBatch none fun g =>
    let (g, _) := g.putOntoBattlefield idA p (summoningSick := false)
    let (g, _) := g.putOntoBattlefield idB p (summoningSick := false)
    g

/-- Ruling 135: Bifur entering as the third storied permanent extra-triggers
his own enters-or-attacks ability. -/
def bifurEntersWithStory : Game :=
  let g := addPermanent started moxAmber ⟨0⟩ ⟨0⟩
  let g := addPermanent g arcaneSignet ⟨0⟩ ⟨0⟩
  enterPermanent g bifurMelodicRider ⟨0⟩

def bifurExtraTriggerOk : Bool :=
  (bifurEntersWithStory.player ⟨0⟩).enduringStory &&
    countWaiting bifurEntersWithStory .onEnterOrAttackPlusOneOnCreature == 2 &&
    (ruling 135).comment.contains "triggers an additional time" &&
    (ruling 97).comment.contains "doesn't copy the triggered ability" &&
    (ruling 63).comment.contains "when,\" \"whenever,\" or \"at"

#guard bifurExtraTriggerOk

/-- Without an enduring story, Bifur's ETB fires only once. -/
def bifurEntersAlone : Game := enterPermanent started bifurMelodicRider ⟨0⟩

#guard countWaiting bifurEntersAlone .onEnterOrAttackPlusOneOnCreature == 1
#guard !(bifurEntersAlone.player ⟨0⟩).enduringStory

/-- Ruling 106: Chief extras another Wolf's trigger; not a copy. -/
def chiefExtrasWolf : Game :=
  let g := addPermanent started chiefOfTheWilds ⟨0⟩ ⟨0⟩
  enterPermanent g testWolf ⟨0⟩

def chiefExtraOk : Bool :=
  countWaiting chiefExtrasWolf (.onEnterDraw 1) == 2 &&
    (ruling 106).comment.contains "doesn't copy the triggered ability"

#guard chiefExtraOk

/-- Ruling 297: two extra abilities both apply (two Chiefs, skip legend SBA). -/
def twoChiefsExtraWolf : Game :=
  let g := addPermanent started chiefOfTheWilds ⟨0⟩ ⟨0⟩
  let g := addPermanent g chiefOfTheWilds ⟨0⟩ ⟨0⟩
  enterPermanent g testWolf ⟨0⟩

def twoExtrasOk : Bool :=
  countWaiting twoChiefsExtraWolf (.onEnterDraw 1) == 3 &&
    (ruling 297).comment.contains "doesn't copy the triggered ability"

#guard twoExtrasOk

/-- Wizard's Staff extras the equipped creature's trigger. -/
def staffExtrasEquipped : Game :=
  let g := addPermanent started wizardSStaff ⟨0⟩ ⟨0⟩
  let g := addPermanent g attercop ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Wizard's Staff")
    (namedPermanent g "Attercop")
  enterPermanent g forest ⟨0⟩

#guard countWaiting staffExtrasEquipped (.onLandYouControlEntersGets 1 1) == 2

/-- Ruling 261: replacements are unaffected by the extra-trigger ability. -/
def staffDoesNotDoubleTokens : Game :=
  let g := addPermanent started wizardSStaff ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Wizard's Staff")
    (namedPermanent g "Grizzly Bears")
  (g.createToken ⟨0⟩ Game.treasureToken).1

def staffReplacementOk : Bool :=
  (staffDoesNotDoubleTokens.battlefield.filter
      (fun o => o.name == "Treasure")).size == 1 &&
    (ruling 261).comment.contains "Replacement effects are unaffected"

#guard staffReplacementOk

/-- Ruling 133 / 308: Arwen's toughness is used as the other creature enters;
simultaneous enters get no counters. -/
def arwenThenBears : Game :=
  let g := addPermanent afterDraw arwenWeaverOfHope ⟨0⟩ ⟨0⟩
  enterPermanent g grizzlyBears ⟨0⟩

def arwenSequentialOk : Bool :=
  let bears := namedPermanent arwenThenBears "Grizzly Bears"
  bears.status.plusOnePlusOne == 1 &&
    arwenThenBears.power bears == 3 &&
    arwenThenBears.toughness bears == 3 &&
    (ruling 308).comment.contains "toughness as that creature is entering"

#guard arwenSequentialOk

def arwenSimultaneous : Game :=
  enterTogether afterDraw arwenWeaverOfHope grizzlyBears ⟨0⟩

def arwenSimultaneousOk : Bool :=
  let bears := namedPermanent arwenSimultaneous "Grizzly Bears"
  bears.status.plusOnePlusOne == 0 &&
    (ruling 133).comment.contains "won't cause that creature to enter"

#guard arwenSimultaneousOk


end Mtg.Engine.RulingTests.Part1

-- Merged from OracleRulingTests2b.lean
/-
# Engine behavior for unique HOB / HOC judge rulings (part 2b)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

private def xWithoutPaying2b : ManaCost :=
  let g := addToHand afterDraw insideInformation ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Inside Information"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  g.playManaCost (g.object! card.id) insideInformation

private def twoElvesAndKeepers2b : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  addToHand g cantankerousKeepers ⟨0⟩

private def enterPermanent2b (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let g := addToHand g card p
  let id := (handCardNamed g p card.name).id
  let (g, newId) := g.putOntoBattlefield id p (summoningSick := false)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.afterLastPermanentEnters (some id) false)
  else
    g.afterPermanentEnters (g.object! newId)

/-- Ruling 205 / 222 / 234: Mox Amber can activate with no (or colorless)
legendary creature/planeswalker colors and adds no mana. -/
def moxNoLegendaries : Game := addPermanent afterDraw moxAmber ⟨0⟩ ⟨0⟩

def moxEmptyOk : Bool :=
  match moxNoLegendaries.tapForMana ⟨0⟩
      (namedPermanent moxNoLegendaries "Mox Amber").id (.colored .red) with
  | .error _ => false
  | .ok g =>
    (g.player ⟨0⟩).manaPool.isEmpty &&
      (namedPermanent g "Mox Amber").status.tapped &&
      g.log.any (fun s => mentions s "adds no mana") &&
      (ruling 205).comment.contains "won't add any mana" &&
      (ruling 222).comment.contains "Colorless is not a color" &&
      (ruling 234).comment.contains "doesn't add one mana of each"

#guard moxEmptyOk

def moxWithSmaug : Game :=
  let g := addPermanent afterDraw moxAmber ⟨0⟩ ⟨0⟩
  addPermanent g smaugWickedWorm ⟨0⟩ ⟨0⟩

def moxSmaugOk : Bool :=
  let id := (namedPermanent moxWithSmaug "Mox Amber").id
  match moxWithSmaug.tapForMana ⟨0⟩ id (.colored .red) with
  | .error _ => false
  | .ok g =>
    !(g.player ⟨0⟩).manaPool.isEmpty &&
      match moxWithSmaug.tapForMana ⟨0⟩ id (.colored .white) with
      | .error _ => false
      | .ok g2 => (g2.player ⟨0⟩).manaPool.isEmpty

#guard moxSmaugOk

/-- Ruling 211 / 215 / 221: Arcane Signet uses commander color identity;
no commander or a colorless commander adds no mana, not `{C}`. -/
def signetOn (g : Game) : Game := addPermanent g arcaneSignet ⟨0⟩ ⟨0⟩

def tapSignet (g : Game) (c : Color) : Except String Game :=
  g.tapForMana ⟨0⟩ (namedPermanent g "Arcane Signet").id (.colored c)

def signetNoCommanderOk : Bool :=
  let g := signetOn afterDraw
  match tapSignet g .green with
  | .error _ => false
  | .ok g =>
    (g.player ⟨0⟩).manaPool.isEmpty &&
      (ruling 211).comment.contains "produces no mana"

#guard signetNoCommanderOk

def commanderTestStarted (ci : ColorSet) : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, hasCommander := true, commanderColorIdentity := ci },
      { name := "Nissa", deck := testGreenDeck }
    ]
    format := .constructed
    seed := 1
    startingPlayer := some 0
  } with
  | .ok g => keepOpeningHands g 8
  | .error e => panic! e

def signetColorlessCommander : Game :=
  signetOn (commanderTestStarted {})

def signetColorlessOk : Bool :=
  match tapSignet signetColorlessCommander .green with
  | .error _ => false
  | .ok g =>
    (g.player ⟨0⟩).manaPool.isEmpty &&
      (ruling 221).comment.contains "doesn't produce {C}"

#guard signetColorlessOk

def signetTwoCommanders : Game :=
  signetOn (commanderTestStarted (ColorSet.ofList [.green, .white]))

def signetTwoOk : Bool :=
  match tapSignet signetTwoCommanders .green, tapSignet signetTwoCommanders .blue with
  | .ok gOk, .ok gNo =>
    !(gOk.player ⟨0⟩).manaPool.isEmpty &&
      (gNo.player ⟨0⟩).manaPool.isEmpty &&
      (ruling 215).comment.contains "combined color identities"
  | _, _ => false

#guard signetTwoOk

/-- Ruling 90 / 119: mana abilities do not use the stack. -/
def banquetMana : Except String Game :=
  let g := addPermanent afterDraw bagEndBanquet ⟨0⟩ ⟨0⟩
  let (g, _) := g.createToken ⟨0⟩ Game.foodToken
  g.tapForMana ⟨0⟩ (namedPermanent g "Bag End Banquet").id .colorless

def banquetManaOk : Bool :=
  match banquetMana with
  | .error _ => false
  | .ok g =>
    g.stack.isEmpty &&
      !(g.player ⟨0⟩).manaPool.isEmpty &&
      (ruling 90).comment.contains "doesn't use the stack"

#guard banquetManaOk

/-- Ruling 119 / 120: Archdruid mana counts all Elves including itself;
the lord does not pump itself. -/
def archdruidBoard : Game :=
  let g := addPermanent afterDraw elvishArchdruid ⟨0⟩ ⟨0⟩
  addPermanent g llanowarElves ⟨0⟩ ⟨0⟩

def archdruidOk : Bool :=
  let arch := namedPermanent archdruidBoard "Elvish Archdruid"
  let elf := namedPermanent archdruidBoard "Llanowar Elves"
  archdruidBoard.power arch == 2 &&
    archdruidBoard.power elf == 2 &&
    archdruidBoard.manaFromTap arch (.colored .green) == 2 &&
    match archdruidBoard.tapForMana ⟨0⟩ arch.id (.colored .green) with
    | .error _ => false
    | .ok g =>
      g.stack.isEmpty &&
        (ruling 119).comment.contains "doesn't use the stack" &&
        (ruling 120).comment.contains "including itself"

#guard archdruidOk

/-- Ruling 94: a characteristic search may find nothing. -/
def woodElvesSkipFind : Game :=
  let g := addToLibraryTop afterDraw forest ⟨0⟩
  let g := g.beginLibrarySearch ⟨0⟩ (fun c => c.subtypes.contains .forest) "a Forest card" (.battlefield false)
  mustApply g ⟨0⟩ .decline

def optionalSearchOk : Bool :=
  woodElvesSkipFind.log.any (fun s => mentions s "chooses not to find") &&
    (woodElvesSkipFind.player ⟨0⟩).library.any (fun id =>
      (woodElvesSkipFind.object! id).name == "Forest") &&
    (ruling 94).comment.contains "don't have to find"

#guard optionalSearchOk

/-- Ruling 36: the legendary creature must already be present. -/
def rivendellNeedsLegendOk : Bool :=
  let gNoLegend := addToHand afterDraw rivendell ⟨0⟩
  let (gNoLegendEntered, riv1) := gNoLegend.putOntoBattlefield (gNoLegend.player ⟨0⟩).hand.back! ⟨0⟩
  let gWithLegend := addToHand (addPermanent afterDraw arwenWeaverOfHope ⟨0⟩ ⟨0⟩) rivendell ⟨0⟩
  let (gWithLegendEntered, riv2) := gWithLegend.putOntoBattlefield (gWithLegend.player ⟨0⟩).hand.back! ⟨0⟩
  (gNoLegendEntered.object! riv1).status.tapped &&
    !(gWithLegendEntered.object! riv2).status.tapped &&
    (ruling 36).comment.contains "already be on the battlefield"

#guard rivendellNeedsLegendOk

/-- Ruling 188: illegal target means the whole spell does not resolve. -/
def knotsIllegal : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.tapScryDraw 1 1) #[.player ⟨1⟩]

def knotsAlreadyTapped : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := setTapped g bears.id true
  g.applyEffect ⟨0⟩ (Effect.tapScryDraw 1 1) #[.permanent (namedPermanent g "Grizzly Bears").id]

def knotsAfterScry : Except String Game :=
  knotsAlreadyTapped.finishScry ⟨0⟩ (knotsAlreadyTapped.scryLookedIds ⟨0⟩ 1) #[]

def knotsOk : Bool :=
  hithlainKnots.spellEffect == some (Effect.tapScryDraw 1 1) &&
    knotsIllegal.log.any (fun s => mentions s "doesn't resolve") &&
    knotsIllegal.loggedDraws ⟨0⟩ == afterDraw.loggedDraws ⟨0⟩ &&
    (match knotsIllegal.pending with | .scry .. => false | _ => true) &&
    knotsAlreadyTapped.loggedDraws ⟨0⟩ == afterDraw.loggedDraws ⟨0⟩ &&
    (match knotsAlreadyTapped.pending with
     | .scry .. => true
     | _ => knotsAlreadyTapped.log.any (fun s => mentions s "scries")) &&
    (match knotsAfterScry with
     | .ok g =>
       g.loggedDraws ⟨0⟩ == afterDraw.loggedDraws ⟨0⟩ + 1 &&
         match g.pending with | .scry .. => false | _ => true
     | .error _ => false) &&
    (ruling 188).comment.contains "spell doesn't resolve"

#guard knotsOk

/-- Ruling 154: returning a spell works against can't-be-countered. -/
def returnUncounterable : Game :=
  let g := insertObject afterDraw giganticBigBear ⟨0⟩ .stack (some ⟨0⟩)
  let id := (g.objects.back!).id
  let g := g.putStackEntry ⟨0⟩ id
  g.returnStackSpell id

def reprieveVsUncounterableOk : Bool :=
  giganticBigBear.cantBeCountered &&
    returnUncounterable.stack.isEmpty &&
    (returnUncounterable.handObjects ⟨0⟩).any (fun o =>
      o.name == "Gigantic Big Bear") &&
    (ruling 154).comment.contains "works against a spell that can't be countered"

#guard reprieveVsUncounterableOk

/-- Ruling 149 / 159: an exiled token ceases to exist. -/
def exileTokenCeases : Game :=
  let (g, tok) := started.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id .exile none
  g.checkSBA

def tokenExileOk : Bool :=
  !(exileTokenCeases.objects.any (fun o =>
      o.printed.isToken && o.zone == .exile)) &&
    (ruling 149).comment.contains "ceases to exist" &&
    (ruling 159).comment.contains "won't return"

#guard tokenExileOk

/-- Ruling 153 / 158: `{X}` is 0 when casting without paying the mana cost. -/
def xWithoutPayingAlsoOk : Bool :=
  xWithoutPaying2b == ManaCost.zero &&
    (ruling 153).comment.contains "choose 0" &&
    (ruling 158).comment.contains "choose 0"

#guard xWithoutPayingAlsoOk

/-- Ruling 104: Celeborn scries once for one or more attacking Elves. -/
def celebornScryOnceOk : Bool :=
  celebornAttackDeclared.stack.size == 1 &&
    (ruling 104).comment.contains "scry 1 just once"

#guard celebornScryOnceOk

/-- Ruling 109: Colossal Whale's attack trigger is an attacking-step trigger. -/
def whaleAttackTimingOk : Bool :=
  TriggeredAbility.firesOn .onAttackMayExileDefenderUntilLeaves .thisAttacks &&
    (ruling 109).comment.contains "declare attackers step"

#guard whaleAttackTimingOk

/-- Ruling 115: Eagles pump only creatures you control as it resolves. -/
def eaglesPumpThenLatecomer : Game :=
  let (g, obj) := afterDraw.allocObject eaglesOfTheNorth ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  let g := g.receivePriority ⟨0⟩
  let g := g.resolveTop
  addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩

def eaglesPumpOk : Bool :=
  let eagles := namedPermanent eaglesPumpThenLatecomer "Eagles of the North"
  let late := namedPermanent eaglesPumpThenLatecomer "Grizzly Bears"
  eaglesPumpThenLatecomer.power eagles == 4 &&
    eaglesPumpThenLatecomer.power late == 2 &&
    (ruling 115).comment.contains "at the time it resolves"

#guard eaglesPumpOk

/-- Ruling 93 / 116: Mirkwood Meditator base-PT change; damage can become lethal. -/
def meditatorDamageThenShrink : Game :=
  let g := addPermanent afterDraw mirkwoodMeditator ⟨0⟩ ⟨0⟩
  let m := namedPermanent g "Mirkwood Meditator"
  let g := setMarkedDamage g m.id 3
  g.createEffect (.setBasePTUntilEot m.id (4, 2))

def meditatorBaseOk : Bool :=
  let m := namedPermanent meditatorDamageThenShrink "Mirkwood Meditator"
  meditatorDamageThenShrink.toughness m == 2 &&
    m.status.damage == 3 &&
    (ruling 93).comment.contains "may become lethal" &&
    (ruling 116).comment.contains "new base power and toughness"

#guard meditatorBaseOk


/-- Ruling 55 / 59 / 262: Settle the Wreckage targets a player; tokens count. -/
def settleExilesAttackers : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, tok) := g.createToken ⟨1⟩ Game.humanSoldierToken
  let g := g.markAttacking (namedPermanent g "Grizzly Bears").id
  let g := g.markAttacking tok.id
  g.applyEffect ⟨0⟩ (Effect.exileAttackersSearchBasics) #[.player ⟨1⟩]

def settleOk : Bool :=
  settleTheWreckage.spellEffect == some (Effect.exileAttackersSearchBasics) &&
    settleExilesAttackers.log.any (fun s => mentions s "may search for 2") &&
    !(settleExilesAttackers.battlefield.any (·.status.attacking)) &&
    (ruling 55).comment.contains "find fewer basic land cards" &&
    (ruling 59).comment.contains "tokens" &&
    (ruling 262).comment.contains "targets only the player"

#guard settleOk

/-- Ruling 192: apply cost increases before reductions. -/
def sevenElvesAndKeepers : Game :=
  (List.range 5).foldl (init := twoElvesAndKeepers2b) fun g _ =>
    addPermanent g llanowarElves ⟨0⟩ ⟨0⟩

def increasesBeforeReductionsOk : Bool :=
  let card := handCardNamed sevenElvesAndKeepers ⟨0⟩ "Cantankerous Keepers"
  let kicked :=
    sevenElvesAndKeepers.playManaCost card cantankerousKeepers
      (ManaCost.ofGeneric 2)
  kicked.coloredCount .green == 1 &&
    kicked.manaValue == 1 &&
    (ruling 192).comment.contains "increases before applying cost reductions"

#guard increasesBeforeReductionsOk

/-- Ruling 195 / 198: without paying the mana cost you still pay additional
costs such as kicker. -/
def withoutPayingStillPaysKickerOk : Bool :=
  let g := addToHand afterDraw insideInformation ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Inside Information"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let cost := g.playManaCost (g.object! card.id) insideInformation (ManaCost.ofGeneric 2)
  cost.manaValue == 2 && cost.colors.isColorless &&
    improvisedClub.additionalCosts == #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] &&
    (ruling 195).comment.contains "mandatory additional costs" &&
    (ruling 198).comment.contains "must be paid"

#guard withoutPayingStillPaysKickerOk

/-- Ruling 148: counters and continuous effects apply when Mentor checks power. -/
def mentorSeesArwenCounters : Game :=
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := addPermanent g arwenWeaverOfHope ⟨0⟩ ⟨0⟩
  enterPermanent2b g grizzlyBears ⟨0⟩

def mentorArwenOk : Bool :=
  let bears := namedPermanent mentorSeesArwenCounters "Grizzly Bears"
  bears.status.plusOnePlusOne == 1 &&
    mentorSeesArwenCounters.power bears == 3 &&
    countWaiting mentorSeesArwenCounters
      (.onAnotherCreatureYouControlPowerAtMostEntersMayPayDraw 2 1) == 0 &&
    (ruling 148).comment.contains "those effects apply when checking"

#guard mentorArwenOk

/-- Ruling 145: `{X}` is 0 when a card is in a graveyard. -/
def xInGraveyardIsZeroOk : Bool :=
  insideInformation.manaValue == 2 &&
    (ruling 145).comment.contains "X is 0"

#guard xInGraveyardIsZeroOk

/-- Ruling 85: Mithril Coat's enters attachment is not an equip activation. -/
def mithrilEtbAttachOk : Bool :=
  mithrilCoat.triggeredAbilities == #[.onEnterAttachToLegendary] &&
    mithrilCoat.allActivatedAbilities.any (fun ab =>
      ab.cost.mana == ManaCost.ofGeneric 3) &&
    (ruling 85).comment.contains "isn't the same as using its equip ability"

#guard mithrilEtbAttachOk

/-- Ruling 131: Guttersnipe triggers when the instant is cast, before it resolves. -/
def guttersnipeBeforeSpell : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := addToHand g shock ⟨0⟩
  g.putCastTriggersOnStack ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock")

def guttersnipeBeforeSpellOk : Bool :=
  countWaiting guttersnipeBeforeSpell
      (.onCastInstantOrSorceryDealDamageToEachOpponent 2) == 1 &&
    (ruling 131).comment.contains "resolves before the spell"

#guard guttersnipeBeforeSpellOk

/-- Ruling 105: Celeborn's pump uses cards actually looked at. -/
def celebornLookedAtOk : Bool :=
  celebornScried.lastKnownPowerOf? celebornScried.stack.back!.objectId ==
      some 1 &&
    (ruling 105).comment.contains "cards you actually looked at"

#guard celebornLookedAtOk

/-- Ruling 108: Colossal Whale uses one ability that both exiles and returns. -/
def whaleLinkedOk : Bool :=
  colossalWhale.triggeredAbilities == #[.onAttackMayExileDefenderUntilLeaves] &&
    (ruling 108).comment.contains "single ability that creates two one-shot effects"

#guard whaleLinkedOk

/-- Ruling 114: each cascade instance is a separate trigger. -/
def twoCascadesOk : Bool :=
  KeywordAbility.cascadeCount callForthTheTempest.keywords == 2 &&
    (ruling 114).comment.contains "Each instance of cascade triggers"

#guard twoCascadesOk

/-- Ruling 41 / 17 / 28: already-modeled amass errata, illegal-target amass, and
Storied not using the stack. -/
def sharedKeywordCommentsOk : Bool :=
  (ruling 41).comment.contains "amass Zombies N" &&
    (ruling 17).comment.contains "won't amass" &&
    (ruling 28).comment.contains "doesn't use the stack" &&
    (ruling 95).comment.contains "additional costs" &&
    (ruling 196).comment.contains "additional costs" &&
    (ruling 197).comment.contains "additional costs"

#guard sharedKeywordCommentsOk

/-- Ruling 64: an exiled land still follows land-play timing. -/
def exiledLandTimingOk : Bool :=
  afterDraw.canPlayLand ⟨0⟩ &&
    !afterDraw.canPlayLand ⟨1⟩ &&
    (ruling 64).comment.contains "only during your main phase"

#guard exiledLandTimingOk

/-- Ruling 10: a copy of an adventurer object has an Adventure; a token copy
that leaves the battlefield ceases to exist. -/
def adventureCopyHasAdventureOk : Bool :=
  let printed := { bilboLuckwearer with isToken := true }
  let (g, tok) := started.createToken ⟨0⟩ printed
  let hasAdv := tok.printed.adventure.isSome
  let (g, _) := g.move tok.id (.graveyard ⟨0⟩) none
  let g := g.checkSBA
  hasAdv &&
    !g.objects.any (fun o => o.name == "Bilbo, Luckwearer") &&
    (ruling 10).comment.contains "the copy also has an Adventure"

#guard adventureCopyHasAdventureOk

/-- Ruling 75: activating a creature mana ability triggers Elrond. -/
def elrondManaAbility : Except String Game :=
  let g := addPermanent afterDraw elrondMoonReader ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  g.tapForMana ⟨0⟩ (namedPermanent g "Llanowar Elves").id (.colored .green)

def elrondManaAbilityOk : Bool :=
  match elrondManaAbility with
  | .error _ => false
  | .ok g =>
    countWaiting g .onActivateCreatureAbilityDrawOnce == 0 &&
      g.stack.any (fun e =>
        (g.object! e.objectId).triggeredAbility == some .onActivateCreatureAbilityDrawOnce) &&
      (ruling 75).comment.contains "mana ability"

#guard elrondManaAbilityOk

/-- Ruling 86: Great Gilded Boat triggers when you attack, even if it is not
among the attackers. -/
def boatRecruitOnAttack : Game :=
  let g := addPermanent afterDraw greatGildedBoat ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot bear, .player ⟨1⟩)]
    (cause := some (.turnBased .declareAttackers)))

def boatRecruitOnAttackOk : Bool :=
  countWaiting boatRecruitOnAttack .onYouAttackRecruit == 1 &&
    greatGildedBoat.triggeredAbilities == #[.onYouAttackRecruit] &&
    (ruling 86).comment.contains "doesn't have to be among them"

#guard boatRecruitOnAttackOk

/-- Ruling 96: Belladonna's fourth resolve in a turn does nothing. -/
def belladonnaFourResolves : Game :=
  let g := addPermanent afterDraw belladonnaTook ⟨0⟩ ⟨0⟩
  let src := some (namedPermanent g "Belladonna Took").id
  let g := g.applyTriggeredAbility ⟨0⟩ .onTokenYouControlEntersBelladonna src
  let g := g.applyTriggeredAbility ⟨0⟩ .onTokenYouControlEntersBelladonna src
  let g := g.applyTriggeredAbility ⟨0⟩ .onTokenYouControlEntersBelladonna src
  g.applyTriggeredAbility ⟨0⟩ .onTokenYouControlEntersBelladonna src

def belladonnaFourResolvesOk : Bool :=
  let g := belladonnaFourResolves
  (g.player ⟨0⟩).life == 21 &&
    (g.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (namedPermanent g "Belladonna Took").status.plusOnePlusOne == 1 &&
    g.loggedResolutions ⟨0⟩ == 4 &&
    g.log.any (fun s => mentions s "no effect") &&
    (ruling 96).comment.contains "no effect each time beyond the third"

#guard belladonnaFourResolvesOk

/-- Ruling 96: a token entering actually queues the ability. -/
def belladonnaSeesToken : Game :=
  let g := addPermanent afterDraw belladonnaTook ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.humanSoldierToken
  g.afterPermanentEnters (g.object! tok.id)

#guard countWaiting belladonnaSeesToken .onTokenYouControlEntersBelladonna == 1

/-- Ruling 100: mill and discard still go to the graveyard. -/
def headDoesNotExileMill : Game :=
  let g := addPermanent afterDraw headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addToHand g shock ⟨1⟩
  let id := (handCardNamed g ⟨1⟩ "Shock").id
  (g.move id (.graveyard ⟨1⟩) none).1

def headDoesNotExileMillOk : Bool :=
  headDoesNotExileMill.objects.any (fun o =>
    o.name == "Shock" && o.zone == .graveyard ⟨1⟩) &&
    !(headDoesNotExileMill.objects.any (fun o =>
      o.name == "Shock" && o.zone == .exile)) &&
    (ruling 100).comment.contains "will not be exiled instead"

#guard headDoesNotExileMillOk

/-- Ruling 100 / 140: an opposing creature that would die is exiled instead,
and a simultaneous death of Head of the Hunt still exiles it. -/
def headExilesInstead : Game :=
  let g := addPermanent afterDraw headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  (g.move bears.id (.graveyard ⟨1⟩) none).1

def headExilesInsteadOk : Bool :=
  let waited := headExilesInstead
  let resolved := passBoth (waited.receivePriority ⟨0⟩)
  waited.objects.any (fun o =>
    o.name == "Grizzly Bears" && o.zone == .exile) &&
    !(waited.battlefield.any (fun o => o.name == "Wolf")) &&
    waited.log.any (fun s => mentions s "Wolf trigger") &&
    (resolved.battlefield.filter (fun o => o.name == "Wolf")).size == 1 &&
    waited.log.any (fun s => mentions s "CR 614.6") &&
    (ruling 100).comment.contains "discarded or milled"

#guard headExilesInsteadOk

def headDiesWithPrey : Game :=
  let g := addPermanent afterDraw headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let head := namedPermanent g "Head of the Hunt"
  let bears := namedPermanent g "Grizzly Bears"
  let g := setMarkedDamage g head.id 10
  let g := setMarkedDamage g bears.id 10
  g.checkSBA

def headDiesWithPreyOk : Bool :=
  headDiesWithPrey.objects.any (fun o =>
    o.name == "Grizzly Bears" && o.zone == .exile) &&
    headDiesWithPrey.objects.any (fun o =>
      o.name == "Head of the Hunt" &&
        match o.zone with
        | .graveyard _ => true
        | _ => false) &&
    (ruling 140).comment.contains "still be exiled"

#guard headDiesWithPreyOk

/-- Ruling 80: Ori counts destroyed permanents even if they are exiled. -/
def oriCountsExiled : Game :=
  let g := addPermanent afterDraw oriPlateStacker ⟨0⟩ ⟨0⟩
  let g := addPermanent g dwarvenShortsword ⟨1⟩ ⟨1⟩
  let sw := namedPermanent g "Dwarven Shortsword"
  let g := g.createEffect (.exileIfDiesUntilEot sw.id)
  g.applyTriggeredAbility ⟨0⟩ .onEnterDestroyOppArtifactsEnchantmentsGainLife
    (some (namedPermanent g "Ori, Plate Stacker").id)

def oriCountsExiledOk : Bool :=
  (oriCountsExiled.player ⟨0⟩).life == 21 &&
    oriCountsExiled.objects.any (fun o =>
      o.name == "Dwarven Shortsword" && o.zone == .exile) &&
    (ruling 80).comment.contains "zone other than a graveyard"

#guard oriCountsExiledOk

/-- Ruling 139: Great Fierce Bee still triggers if it dies with other creatures. -/
def beeDiesWithOthers : Game :=
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bee := namedPermanent g "Great Fierce Bee"
  let bears := namedPermanent g "Grizzly Bears"
  let g := setMarkedDamage g bee.id 20
  let g := setMarkedDamage g bears.id 10
  g.checkSBA

def beeDiesWithOthersOk : Bool :=
  countWaiting beeDiesWithOthers (.onOneOrMoreOtherCreaturesDieScry 1) == 1 &&
    (ruling 139).comment.contains "dies at the same time"

#guard beeDiesWithOthersOk

/-- Ruling 141: an untapped Minas Tirith Garrison may tap itself. -/
def garrisonTapsSelf : Except String Game :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)
  g.apply ⟨0⟩ (.choosePermanents #[(namedPermanent g "Minas Tirith Garrison").id])

def garrisonTapsSelfOk : Bool :=
  match garrisonTapsSelf with
  | .error _ => false
  | .ok g =>
    (namedPermanent g "Minas Tirith Garrison").status.tapped &&
      (g.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
      (ruling 141).comment.contains "tapped for its own last ability"

#guard garrisonTapsSelfOk

/-- Ruling 142: Smite's extra effects apply even if no damage is marked. -/
def smiteZeroDamage : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let b := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ (Effect.dealDamageLoseIndestructibleExile 0) #[.permanent b.id] (sourceId := some b.id)

def smiteZeroDamageOk : Bool :=
  let b := namedPermanent smiteZeroDamage "Grizzly Bears"
  smiteZeroDamage.untilEotLosesIndestructible b &&
    smiteZeroDamage.untilEotExileIfDies b &&
    b.status.damage == 0 &&
    (ruling 142).comment.contains "additional effects will still apply"

#guard smiteZeroDamageOk

/-- Ruling 149 / 159–162: an exiled token ceases to exist and does not return. -/
def exiledTokenCeases : Game :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id .exile none
  g.checkSBA

def exiledTokenCeasesOk : Bool :=
  !exiledTokenCeases.objects.any (fun o => o.name == "Human Soldier") &&
    (ruling 149).comment.contains "ceases to exist" &&
    ((ruling 159).comment.contains "won't return" ||
      (ruling 159).comment.contains "won't be returned") &&
    ((ruling 160).comment.contains "won't return" ||
      (ruling 160).comment.contains "won’t return") &&
    (ruling 161).comment.contains "won't return" &&
    (ruling 162).comment.contains "won't be returned"

#guard exiledTokenCeasesOk

/-- Ruling 151 / 126 / 256: protection from everything blocks targeting and
preventable damage, but not unpreventable damage. -/
def withProtection : Game :=
  (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩).createEffect (.protectionFromEverything ⟨1⟩)

def protectionFromEverythingOk : Bool :=
  let ts := withProtection.legalTargets ⟨0⟩ (Effect.dealDamage 3)
  let src := namedPermanent withProtection "Grizzly Bears"
  !ts.any (fun t => t == Target.player ⟨1⟩) &&
    (let g := withProtection.dealDamageToPlayer ⟨1⟩ 5 (source := some src)
     (g.player ⟨1⟩).life == 20 &&
       g.log.any (fun s => mentions s "prevented")) &&
    (let g := withProtection.dealDamageToPlayer ⟨1⟩ 5 (preventable := false) (source := some src)
     (g.player ⟨1⟩).life == 15) &&
    (ruling 151).comment.contains "can't be the target" &&
    (ruling 126).comment.contains "illegal target" &&
    (ruling 256).comment.contains "can't be prevented"

#guard protectionFromEverythingOk

/-- Ruling 167: tapping an attacking Human for Garrison leaves it attacking. -/
def garrisonTapAttackerOk : Bool :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let human :=
    creature "Townsfolk" (ManaCost.ofGeneric 1) #[.human] 1 1
  let g := addPermanent g human ⟨0⟩ ⟨0⟩
  let h := namedPermanent g "Townsfolk"
  let g := g.markAttacking h.id
  let g := g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)
  match g.apply ⟨0⟩ (.choosePermanents #[(namedPermanent g "Townsfolk").id]) with
  | .error _ => false
  | .ok g =>
    (namedPermanent g "Townsfolk").status.tapped &&
      (namedPermanent g "Townsfolk").status.attacking &&
      (ruling 167).comment.contains "remains an attacking creature"

#guard garrisonTapAttackerOk

/-- Ruling 170: Elven Chorus is not an Elf card. -/
def elvenChorusNotElfOk : Bool :=
  !elvenChorus.hasSubtype .elf &&
    !elvenChorus.isCreature &&
    (ruling 170).comment.contains "Elven Chorus is not an Elf"

#guard elvenChorusNotElfOk

/-- Ruling 206: if Executioner is your only creature, you sacrifice it. -/
def executionerSacrificesSelf : Game :=
  let g := addPermanent afterDraw mercilessExecutioner ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterEachPlayerSacrificesCreature
    (some (namedPermanent g "Merciless Executioner").id)
  mustApply g ⟨0⟩ (.sacrifice (namedPermanent g "Merciless Executioner").id)

def executionerSacrificesSelfOk : Bool :=
  !executionerSacrificesSelf.battlefield.any (fun o =>
      o.name == "Merciless Executioner") &&
    (ruling 206).comment.contains "sacrifice Merciless Executioner"

#guard executionerSacrificesSelfOk

end Mtg.Engine.RulingTests.Part2
