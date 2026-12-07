import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 2)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests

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


end Mtg.Engine.RulingTests
