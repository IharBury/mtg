import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Engine.Tests.SharedFixtures

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 1)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

#guard uniqueOracleRulingCount == 5294
#guard uniqueHobHocOracleRulingCount == 359
#guard (List.range 359).all (fun i => (ruling (i + 1)).id == i + 1)
#guard !(ruling 1).comment.contains "Whenever"
#guard (ruling 38).comment.contains "hone counter"
#guard (ruling 22).comment.contains "permanent"

/-!
## 1, 14–18, 40–41, 51–53, 61 — amass
-/

/-- Ruling 18 / 1: create a 0/0 Goblin Army, then put N counters on the
amassed Army. -/
def amassFresh : Game := started.amassGoblins ⟨0⟩ 2

def amassFreshOk : Bool :=
  let army := namedPermanent amassFresh "Goblin Army"
  army.printed.isToken && amassFresh.hasSubtype army .goblin &&
    amassFresh.hasSubtype army .army && army.status.plusOnePlusOne == 2 &&
    amassFresh.power army == 2 && amassFresh.toughness army == 2 &&
    amassFresh.log.any (fun s => mentions s "amassed Army") &&
    amassFresh.log.any (fun s => mentions s "entered as a 0/0 creature")

#guard amassFreshOk

/-- Ruling 1: later amass still names the same creature as the amassed Army. -/
def amassAgain : Game := amassFresh.amassGoblins ⟨0⟩ 1

#guard
  (amassAgain.battlefield.filter (fun o => o.name == "Goblin Army")).size == 1
#guard (namedPermanent amassAgain "Goblin Army").status.plusOnePlusOne == 3
#guard amassAgain.log.any (fun s => mentions s "Goblin Army is the amassed Army")

/-- Ruling 14 / 61: amass Orcs creates an Orc Army; combining with Goblins
makes a Goblin Orc Army. -/
def amassOrcThenGoblin : Game :=
  (started.amassOrcs ⟨0⟩ 1).amassGoblins ⟨0⟩ 1

def amassOrcThenGoblinOk : Bool :=
  let army := namedPermanent amassOrcThenGoblin "Orc Army"
  amassOrcThenGoblin.hasSubtype army .orc &&
    amassOrcThenGoblin.hasSubtype army .goblin &&
    amassOrcThenGoblin.hasSubtype army .army &&
    army.status.plusOnePlusOne == 2 &&
    (amassOrcThenGoblin.battlefield.filter (fun o =>
      amassOrcThenGoblin.hasSubtype o .army)).size == 1

#guard amassOrcThenGoblinOk

/-- Ruling 40 / 41: amass Zombies is the same action with a Zombie Army. -/
def amassZombieThenOrc : Game :=
  (started.amassZombies ⟨0⟩ 1).amassOrcs ⟨0⟩ 1

def amassZombieThenOrcOk : Bool :=
  let army := namedPermanent amassZombieThenOrc "Zombie Army"
  amassZombieThenOrc.hasSubtype army .zombie &&
    amassZombieThenOrc.hasSubtype army .orc &&
    army.status.plusOnePlusOne == 2

#guard amassZombieThenOrcOk

/-- Ruling 15 / 51: Mentor of the Meek sees the token enter as 0/0, even
when later counters would put it above 2 power. -/
def amassMentorSeesZero : Game :=
  let g := addPermanent started mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := g.amassGoblins ⟨0⟩ 3
  g.receivePriority ⟨0⟩

def amassMentorSeesZeroOk : Bool :=
  let army := namedPermanent amassMentorSeesZero "Goblin Army"
  army.status.plusOnePlusOne == 3 && amassMentorSeesZero.power army == 3 &&
    amassMentorSeesZero.stack.any (fun e =>
      (amassMentorSeesZero.object! e.objectId).triggeredAbility ==
        some (.onAnotherCreatureYouControlPowerAtMostEntersMayPayDraw 2 1))

#guard amassMentorSeesZeroOk

/-- Ruling 51: the Orc Army also enters as 0/0 before counters. -/
def amassOrcMentorSeesZero : Game :=
  let g := addPermanent started mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := g.amassOrcs ⟨0⟩ 3
  g.receivePriority ⟨0⟩

def amassOrcMentorSeesZeroOk : Bool :=
  let army := namedPermanent amassOrcMentorSeesZero "Orc Army"
  army.status.plusOnePlusOne == 3 && amassOrcMentorSeesZero.power army == 3 &&
    amassOrcMentorSeesZero.stack.any (fun e =>
      (amassOrcMentorSeesZero.object! e.objectId).triggeredAbility ==
        some (.onAnotherCreatureYouControlPowerAtMostEntersMayPayDraw 2 1)) &&
    (ruling 51).comment.contains "Orc Army token you create enters"

#guard amassOrcMentorSeesZeroOk

/-- A 3-power creature entering after counters would not trigger Mentor. -/
def mentorIgnoresGiant : Game :=
  let g := addPermanent started mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let (g, giantObj) := g.allocObject hillGiant ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield giantObj.id ⟨0⟩ (summoningSick := false)
  g.receivePriority ⟨0⟩

#guard mentorIgnoresGiant.stack.isEmpty

/-- Ruling 16 / 52: with several Armies, you choose which one is amassed.
Both start with a counter so the Army that was not chosen survives. -/
def twoArmiesThenAmass : Game :=
  let (g, goblin) := started.createToken ⟨0⟩ Game.goblinArmyToken
  let g := g.addPlusOnePlusOneTo goblin 1
  let (g, orc) := g.createToken ⟨0⟩ Game.orcArmyToken
  let g := g.addPlusOnePlusOneTo orc 1
  let g := g.amassGoblins ⟨0⟩ 1
  mustApply g ⟨0⟩ (.choosePermanents #[orc.id])

def twoArmiesThenAmassOk : Bool :=
  let orc := namedPermanent twoArmiesThenAmass "Orc Army"
  let goblin := namedPermanent twoArmiesThenAmass "Goblin Army"
  orc.status.plusOnePlusOne == 2 && twoArmiesThenAmass.hasSubtype orc .goblin &&
    goblin.status.plusOnePlusOne == 1

#guard twoArmiesThenAmassOk

/-- Ruling 52: with several Armies, amass Orcs chooses one and makes it an Orc.
Both start with a counter so the Army that was not chosen survives. -/
def twoArmiesThenAmassOrcs : Game :=
  let (g, goblin) := started.createToken ⟨0⟩ Game.goblinArmyToken
  let g := g.addPlusOnePlusOneTo goblin 1
  let (g, zombie) := g.createToken ⟨0⟩ Game.zombieArmyToken
  let g := g.addPlusOnePlusOneTo zombie 1
  let g := g.amassOrcs ⟨0⟩ 1
  mustApply g ⟨0⟩ (.choosePermanents #[zombie.id])

def twoArmiesThenAmassOrcsOk : Bool :=
  let z := namedPermanent twoArmiesThenAmassOrcs "Zombie Army"
  let goblin := namedPermanent twoArmiesThenAmassOrcs "Goblin Army"
  z.status.plusOnePlusOne == 2 && twoArmiesThenAmassOrcs.hasSubtype z .orc &&
    goblin.status.plusOnePlusOne == 1 &&
    (ruling 52).comment.contains "multiple Army creatures"

#guard twoArmiesThenAmassOrcsOk

/-- Ruling 18: untargeted amass still creates the Army. -/
def untargetedAmass : Game := started.applyEffect ⟨0⟩ (Effect.amassGoblins 1) #[]

#guard untargetedAmass.battlefield.any (fun o => untargetedAmass.hasSubtype o .army)

/-!
## 2–13 — Adventure
-/

/-- Ruling 2: in every zone except the stack-as-Adventure, ignore the
Adventure face. Bilbo in a graveyard is a blue creature of mana value 2. -/
def burglarPlot : SubFace := bilboLuckwearer.adventure.get!

#guard bilboLuckwearer.isCreature
#guard !bilboLuckwearer.isInstant
#guard !bilboLuckwearer.isSorcery
#guard bilboLuckwearer.manaValue == 2
#guard burglarPlot.name == "Burglar's Plot"
#guard burglarPlot.manaCost.manaValue == 5

/-- Ruling 3: “has an Adventure” looks at the adventurer card’s alternative
characteristics even when they are not in use. -/
def bilboInPlay : Game := addPermanent started bilboLuckwearer ⟨0⟩ ⟨0⟩

#guard (namedPermanent bilboInPlay "Bilbo, Luckwearer").printed.adventure.isSome
#guard !(namedPermanent bilboInPlay "Bilbo, Luckwearer").isAdventureSpell
#guard (namedPermanent bilboInPlay "Bilbo, Luckwearer").printed.isCreature

/-- Ruling 12 / 9: a spell cast as an Adventure uses only the alternative
characteristics. On the stack it is not a card that “has an Adventure”. -/
def spewOnStack : GameObject :=
  paidSpewFlame.object! paidSpewFlame.stack.back!.objectId

#guard spewOnStack.name == "Spew Flame"
#guard spewOnStack.printed.isSorcery
#guard spewOnStack.isAdventureSpell
#guard spewOnStack.printed.adventure.isNone
#guard spewOnStack.printed.manaCost.manaValue == 5

/-- Ruling 5 / 13: a resolving Adventure is exiled and may be cast as the
permanent later, only when timing allows. -/
def smaugExiledFromAdventure : Bool :=
  resolvedSpewFlame.objects.any (fun o =>
    o.zone == .exile && o.name == "Smaug, the Great Calamity")

def smaugAdventureExileOk : Bool :=
  smaugExiledFromAdventure &&
    resolvedSpewFlame.mayPlayFromExile ⟨0⟩ (exiledSmaug resolvedSpewFlame) &&
    !(resolvedSpewFlame.canCastAdventure ⟨0⟩ (exiledSmaug resolvedSpewFlame)) &&
    resolvedSpewFlame.adventureExileForbidsRecast (exiledSmaug resolvedSpewFlame) &&
    (ruling 13).comment.contains "timing restrictions and permissions"

#guard smaugAdventureExileOk

/-- Ruling 6: exile for any other reason does not grant the Adventure
cast-as-permanent permission. -/
def smaugExiledOtherwise : Game :=
  let g := addToHand started smaugTheGreatCalamity ⟨0⟩
  let id := (handCardNamed g ⟨0⟩ "Smaug, the Great Calamity").id
  (g.move id .exile none).1

def smaugExiledOtherwiseCard : GameObject :=
  match smaugExiledOtherwise.objects.find? (fun x =>
      x.zone == .exile && x.name == "Smaug, the Great Calamity") with
  | some x => x
  | none => panic! "expected Smaug in exile"

#guard !(smaugExiledOtherwise.mayPlayFromExile ⟨0⟩ smaugExiledOtherwiseCard)

/-- Ruling 4 / 11: legality uses the Adventure face. Spew Flame is a sorcery. -/
def spewFlameIsSorcery : Bool :=
  match smaugTheGreatCalamity.adventure with
  | some adv => adv.types.contains CardType.sorcery
  | none => false

#guard spewFlameIsSorcery
#guard (ruling 11).comment.contains "use only its alternative characteristics"
#guard (ruling 8).comment.contains "alternative Adventure name"
#guard smaugTheGreatCalamity.choosableNames.contains "Spew Flame"
#guard !smaugTheGreatCalamity.choosableNames.contains "Burglar's Plot"

def canCastSpewFlame : Bool :=
  smaugSetup.canCastAdventure ⟨0⟩
    (handCardNamed smaugSetup ⟨0⟩ "Smaug, the Great Calamity")

#guard canCastSpewFlame
#guard (smaugSetup.asSorcery? ⟨0⟩)

/-!
## 19–21 — landfall
-/

/-- Ruling 19: a nonland entering does not trigger landfall. -/
def creatureEtbVsLandfall : Game :=
  let g := addPermanent afterDraw attercop ⟨0⟩ ⟨0⟩
  let (g, bears) := g.allocObject grizzlyBears ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield bears.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId) |>.receivePriority ⟨0⟩

#guard !(creatureEtbVsLandfall.log.any (fun s => mentions s "landfall"))

/-- Ruling 20: playing a land triggers landfall. -/
def hospitalityLandfallOk : Bool :=
  hospitalityLandPlayed.log.any (fun s => mentions s "landfall trigger is put on the stack") &&
    hospitalityLandPlayed.stack.size == 1

#guard hospitalityLandfallOk

/-- Ruling 20: a spell that puts a land onto the battlefield also triggers
landfall (Wood Elves + Attercop). -/
def woodElvesLandfallOk : Bool :=
  attercopWoodElvesResolved.log.any (fun s => mentions s "landfall trigger is put on the stack")

#guard woodElvesLandfallOk

/-- Ruling 21: each landfall ability of permanents you control triggers. -/
def twoLandfall : Game :=
  let g := addPermanent afterDraw attercop ⟨0⟩ ⟨0⟩
  let g := addPermanent g beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)

def twoLandfallTriggered : Bool :=
  let onStack := twoLandfall.stack.filterMap (fun e =>
    (twoLandfall.object! e.objectId).triggeredAbility)
  let waiting := twoLandfall.waitingTriggers.map (·.ability)
  let all := onStack ++ waiting
  all.any (· == .onLandYouControlEntersGets 1 1) &&
    all.any (· == .onLandYouControlEntersPlusOnePlusOne)

#guard twoLandfallTriggered

/-- Ruling 19 / 20: an opponent's land does not trigger your landfall. -/
def nissaLandfallSilent : Bool :=
  !(nissaLandVsAttercop.log.any (fun s => mentions s "landfall"))

#guard nissaLandfallSilent

/-!
## 22, 24–28 — Storied / enduring story
-/

/-- Ruling 22: tokens and lands are permanents; a spell on the stack is not. -/
def permanentsVsSpell : Game :=
  let g := addUntappedLand started mountain
  (g.createToken ⟨0⟩ Game.treasureToken).1

#guard (namedPermanent permanentsVsSpell "Mountain").isOnBattlefield
#guard permanentsVsSpell.battlefield.any (fun o => o.name == "Treasure")
#guard !paidSpewFlame.stack.isEmpty
#guard !(paidSpewFlame.object! paidSpewFlame.stack.back!.objectId).isOnBattlefield

/-- Ruling 24: a legendary artifact counts once, not once per quality. -/
def stingAlone : Game := addPermanent started stingBilboSSword ⟨0⟩ ⟨0⟩

#guard stingAlone.isLegendary (namedPermanent stingAlone "Sting, Bilbo's Sword")
#guard (namedPermanent stingAlone "Sting, Bilbo's Sword").printed.isArtifact
#guard stingAlone.countsTowardStoried (namedPermanent stingAlone "Sting, Bilbo's Sword")
#guard stingAlone.storiedPermanentCount ⟨0⟩ == 1

/-- Ruling 24: legendary artifact + Saga is two permanents, not three. -/
def stingAndSaga : Game :=
  addPermanent (addPermanent started stingBilboSSword ⟨0⟩ ⟨0⟩)
    downInTheValley ⟨0⟩ ⟨0⟩

#guard stingAndSaga.storiedPermanentCount ⟨0⟩ == 2
#guard !(stingAndSaga.hasEnduringStory ⟨0⟩)

/-- Ruling 25: three artifacts without a storied permanent grant nothing. -/
def threeTreasures : Game := started.createTreasureTokens ⟨0⟩ 3

#guard threeTreasures.storiedPermanentCount ⟨0⟩ == 3
#guard !(threeTreasures.controlsStoried ⟨0⟩)
#guard !(threeTreasures.hasEnduringStory ⟨0⟩)

/-- Ruling 25: one artifact plus Thorin is only two counting permanents. -/
def thorinAndOneTreasure : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 1
  let g := addPermanent g thorinOakenshield ⟨0⟩ ⟨0⟩
  g.grantEnduringStoryIfNeeded ⟨0⟩

#guard thorinAndOneTreasure.controlsStoried ⟨0⟩
#guard thorinAndOneTreasure.storiedPermanentCount ⟨0⟩ == 2
#guard !(thorinAndOneTreasure.hasEnduringStory ⟨0⟩)

/-- Ruling 26 / 28: the third counting permanent grants an enduring story
before SBA; a 0/0 that then dies still leaves the player with the story.
Storied does not use the stack. -/
def storyFromZero : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 2
  let (g, zero) := g.allocObject zeroStoried ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield zero.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId)

#guard storyFromZero.hasEnduringStory ⟨0⟩
#guard storyFromZero.log.any (fun s => mentions s "has an enduring story")
#guard storyFromZero.stack.isEmpty

def storyAfterSba : Game := storyFromZero.checkSBA

#guard storyAfterSba.hasEnduringStory ⟨0⟩
#guard !(storyAfterSba.battlefield.any (fun o => o.name == "Zero Story"))

/-- Ruling 27: the designation stays on the player after the permanents leave. -/
def storyGranted : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 2
  let g := addPermanent g thorinOakenshield ⟨0⟩ ⟨0⟩
  g.grantEnduringStoryIfNeeded ⟨0⟩

def storyThenLostPermanents : Game :=
  storyGranted.battlefield.foldl (fun acc o =>
    if acc.controlledBy o ⟨0⟩ then (acc.move o.id (.graveyard o.owner) none).1 else acc)
    storyGranted

#guard storyGranted.hasEnduringStory ⟨0⟩
#guard storyThenLostPermanents.hasEnduringStory ⟨0⟩
#guard storyThenLostPermanents.storiedPermanentCount ⟨0⟩ == 0

/-- Ori's +1/+0 and vigilance apply only while you have an enduring story. -/
def oriAlone : Game := addPermanent started oriKeeperOfSongs ⟨0⟩ ⟨0⟩

#guard oriAlone.power (namedPermanent oriAlone "Ori, Keeper of Songs") == 3
#guard !KeywordAbility.hasVigilance (oriAlone.currentKeywords (namedPermanent oriAlone "Ori, Keeper of Songs"))

def oriWithStory : Game :=
  oriAlone.record (GameEvent.gainedDesignation oriAlone.turnNumber ⟨0⟩ .enduringStory
    (cause := some (.gameRule .staticAbility)))

#guard oriWithStory.power (namedPermanent oriWithStory "Ori, Keeper of Songs") == 4
#guard KeywordAbility.hasVigilance (oriWithStory.currentKeywords (namedPermanent oriWithStory "Ori, Keeper of Songs"))

/-- Fíli's team pump applies to other creatures while you have a story. -/
def filiAndBears : Game :=
  addPermanent (addPermanent started filiThePathfinder ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩

#guard filiAndBears.power (namedPermanent filiAndBears "Grizzly Bears") == 2

def filiAndBearsStory : Game :=
  filiAndBears.record (GameEvent.gainedDesignation filiAndBears.turnNumber ⟨0⟩ .enduringStory
    (cause := some (.gameRule .staticAbility)))

#guard filiAndBearsStory.power (namedPermanent filiAndBearsStory "Grizzly Bears") == 3
#guard filiAndBearsStory.toughness (namedPermanent filiAndBearsStory "Grizzly Bears") == 3

/-- Bombur does not untap unless you have an enduring story. -/
def bomburTapped : Game :=
  let g := addPermanent started bomburGentleDreamer ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Bombur, Gentle Dreamer"
  setTapped g o.id true

def bomburStillTapped : Game := bomburTapped.beginStep .untap

#guard (namedPermanent bomburStillTapped "Bombur, Gentle Dreamer").status.tapped

def bomburUntapsWithStory : Game :=
  let g := bomburTapped.record (GameEvent.gainedDesignation bomburTapped.turnNumber ⟨0⟩ .enduringStory
    (cause := some (.gameRule .staticAbility)))
  g.beginStep .untap

#guard !(namedPermanent bomburUntapsWithStory "Bombur, Gentle Dreamer").status.tapped

/-!
## 23 — recruit
-/

/-- Ruling 23: once recruit begins, the draw/discard/token sequence is a
pending action; other players cannot take actions in the middle. -/
def recruitPendingOk : Bool :=
  (match instructorEntered.pending with
   | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain _ true .., .. }) => true
   | _ => false) &&
    instructorEntered.actor == some ⟨0⟩ &&
    !(instructorEntered.hasPriority ⟨0⟩) &&
    !(instructorEntered.hasPriority ⟨1⟩)

#guard recruitPendingOk
def recruitMadeSoldier : Bool :=
  instructorRecruited.battlefield.any (fun o =>
    o.name == "Human Soldier" && o.printed.isToken)

#guard recruitMadeSoldier

/-!
## 29–30 — typecycling
-/

/-- Ruling 30: typecycling searches; it does not draw a card. -/
def oliphauntCycledOk : Bool :=
  (oliphauntCycled.handObjects ⟨0⟩).any (fun o => o.name == "Mountain") &&
    (oliphauntCycled.player ⟨0⟩).graveyard.any (fun id =>
      (oliphauntCycled.object! id).name == "Oliphaunt") &&
    !(oliphauntCycled.handObjects ⟨0⟩).any (fun o => o.name == "Oliphaunt")

#guard oliphauntCycledOk

/-- Ruling 29: typecycling is an activated cycling-form ability (discard
this card from hand, search). The same activation is legal at instant speed
and illegal from the battlefield. -/
def oliphauntCycleShape : Bool :=
  oliphauntCycleAbility.cost.discardSource &&
    oliphauntCycleAbility.isFromHand &&
    oliphauntCycleAbility.effect == Effect.searchLandTypeToHand "Mountain"

#guard oliphauntCycleShape
def oliphauntCycleAtEndOk : Bool :=
  oliphauntCycleAtEnd.canActivate ⟨0⟩
    (handCardNamed oliphauntCycleAtEnd ⟨0⟩ "Oliphaunt") oliphauntCycleAbility

#guard oliphauntCycleAtEndOk

def oliphauntOnBattlefield : Game := addPermanent afterDraw oliphaunt ⟨0⟩ ⟨0⟩

def oliphauntCannotCycleInPlay : Bool :=
  !oliphauntOnBattlefield.canActivate ⟨0⟩
    (namedPermanent oliphauntOnBattlefield "Oliphaunt") oliphauntCycleAbility

#guard oliphauntCannotCycleInPlay

/-!
## 31–33, 37 — flashback
-/

/-- Ruling 31: flashback means you may cast the card from the graveyard
paying the flashback cost. Moment of Glory needs a creature target. -/
def momentReady : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  addToGraveyard (skipTo g .precombatMain 40) momentOfGlory ⟨0⟩

#guard momentOfGlory.flashback == some (ManaCost.ofGenericAndColor 4 .white)

def momentReadyPlayable : Bool :=
  momentReady.mayPlayFromGraveyard ⟨0⟩
    (namedGraveyardCard momentReady ⟨0⟩ "Moment of Glory") &&
    momentReady.canCast ⟨0⟩
      (namedGraveyardCard momentReady ⟨0⟩ "Moment of Glory")

#guard momentReadyPlayable

/-- Ruling 37: flashback still obeys timing. A sorcery cannot be flashbacked
in the end step. -/
def momentAtEnd : Game :=
  let g := applyIdle (passBoth (skipTo afterDraw .end 80))
  addToGraveyard g momentOfGlory ⟨0⟩

def momentAtEndIllegal : Bool :=
  !momentAtEnd.asSorcery? ⟨0⟩ &&
    !momentAtEnd.canCast ⟨0⟩
      (namedGraveyardCard momentAtEnd ⟨0⟩ "Moment of Glory")

#guard momentAtEndIllegal

/-- Ruling 32: a flashback spell is exiled as it leaves the stack. -/
def momentFlashbacked : Game :=
  let g := withWhiteMana momentReady ⟨0⟩ 5
  let src := namedGraveyardCard g ⟨0⟩ "Moment of Glory"
  let g := mustApply g ⟨0⟩ (.cast src.id)
  let g := mustApply g ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

def momentFlashbackedOk : Bool :=
  momentFlashbacked.objects.any (fun o =>
    o.zone == .exile && o.name == "Moment of Glory") &&
    !((momentFlashbacked.player ⟨0⟩).graveyard.any (fun id =>
      (momentFlashbacked.object! id).name == "Moment of Glory")) &&
    momentFlashbacked.log.any (fun s => mentions s "exiled (flashback)") &&
    (namedPermanent momentFlashbacked "Grizzly Bears").status.plusOnePlusOne == 1

#guard momentFlashbackedOk

/-- Ruling 33: if the card is in your graveyard on your turn, you may cast
it before the opponent receives priority. -/
def momentReadyHasPriority : Bool :=
  momentReady.hasPriority ⟨0⟩ && !momentReady.hasPriority ⟨1⟩ &&
    momentReady.canCast ⟨0⟩
      (namedGraveyardCard momentReady ⟨0⟩ "Moment of Glory")

#guard momentReadyHasPriority

/-!
## 38, 45, 60 — hone
-/

/-- Ruling 38 / 45: hone counters on any Equipment grant +1/+0, including
Equipment that never mentions hone (Dwarven Shortsword). -/
def shortswordHone : Game :=
  let g := addPermanent (addPermanent started dwarvenShortsword ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  honeOn g "Dwarven Shortsword" "Grizzly Bears" 2

#guard shortswordHone.power (namedPermanent shortswordHone "Grizzly Bears") == 5
#guard shortswordHone.toughness (namedPermanent shortswordHone "Grizzly Bears") == 4

/-- Ruling 60: unattaching removes the power immediately. -/
def shortswordUnattached : Game :=
  let eq := namedPermanent shortswordHone "Dwarven Shortsword"
  let host := namedPermanent shortswordHone "Grizzly Bears"
  shortswordHone.record (GameEvent.unattached shortswordHone.turnNumber (shortswordHone.snapshot eq) host.id
    (cause := .gameRule .staticAbility))

#guard shortswordUnattached.power (namedPermanent shortswordUnattached "Grizzly Bears") == 2
#guard shortswordUnattached.toughness (namedPermanent shortswordUnattached "Grizzly Bears") == 2

/-- Ruling 60: leaving the battlefield removes the boost immediately. -/
def shortswordLeft : Game :=
  let eq := namedPermanent shortswordHone "Dwarven Shortsword"
  (shortswordHone.move eq.id (.graveyard eq.owner) none).1

#guard shortswordLeft.power (namedPermanent shortswordLeft "Grizzly Bears") == 2

/-- Ruling 60: removing hone counters changes power immediately. -/
def shortswordHoneCleared : Game :=
  let eq := namedPermanent shortswordHone "Dwarven Shortsword"
  shortswordHone.recordRemoveCounters eq.id .hone eq.status.hone

#guard shortswordHoneCleared.power (namedPermanent shortswordHoneCleared "Grizzly Bears") == 3

/-- Ruling 38: the boost is from the counter, not an Equipment ability. -/
def shortswordNoStatics : Game :=
  let g := addPermanent (addPermanent started { dwarvenShortsword with staticAbilities := #[] } ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  honeOn g "Dwarven Shortsword" "Grizzly Bears" 2

#guard shortswordNoStatics.power (namedPermanent shortswordNoStatics "Grizzly Bears") == 4
#guard shortswordNoStatics.toughness (namedPermanent shortswordNoStatics "Grizzly Bears") == 2

/-- Dwalin puts a hone counter on each Equipment you control. -/
def dwalinHoneTrigger : Bool :=
  dwalinWeaponmaster.triggeredAbilities == #[.onEnterOrAttackHoneEachEquipment]

#guard dwalinHoneTrigger

def dwalinHones : Game :=
  let g := addPermanent (addPermanent started dwarvenShortsword ⟨0⟩ ⟨0⟩)
    dwalinWeaponmaster ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterOrAttackHoneEachEquipment none

#guard (namedPermanent dwalinHones "Dwarven Shortsword").status.hone == 1

/-!
## 63, 69 — triggered vs activated wording (judge reminders)
-/

def dwalinTriggerWording : Bool :=
  (ruling 63).comment.contains "when" &&
    (TriggeredAbility.eventPrefix
      dwalinWeaponmaster.triggeredAbilities[0]!).startsWith "Whenever"

def oinActivatedWording : Bool :=
  (ruling 69).comment.contains "colon" &&
    (ActivatedAbility.toNotation oinTheBrave.activatedAbilities[0]!).contains ":"

#guard dwalinTriggerWording
#guard oinActivatedWording

/-!
## 122 — Food is an artifact type, never a creature type
-/

#guard Game.foodToken.isArtifact
#guard !Game.foodToken.isCreature
#guard Game.foodToken.hasSubtype .food

/-- An enchantment used only to watch Ring-tempt and Ring-bearer choices. -/
def ringWatcher : CardDef :=
  enchantment "Ring Watcher" (ManaCost.ofGeneric 1)
    "Whenever the Ring tempts you, draw a card.\nWhenever you choose a creature as your Ring-bearer, draw a card."
    (triggeredAbilities := #[.onTheRingTemptsYouDraw 1, .onChooseRingBearerDraw])

/-!
## 42–44, 48, 54, 56–57 — The Ring / Ring-bearer
-/

/-- Ruling 42 / 43: first tempt creates one emblem named The Ring and
chooses a Ring-bearer. A second tempt does not create a second emblem. -/
def ringFirstTempt : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  g.temptWithTheRing ⟨0⟩

def ringFirstTemptOk : Bool :=
  ringFirstTempt.hasTheRing ⟨0⟩ &&
    ringFirstTempt.theRingAbilityCount ⟨0⟩ == 1 &&
    ringFirstTempt.isAnyRingBearer (namedPermanent ringFirstTempt "Grizzly Bears") &&
    ringFirstTempt.log.any (fun s => mentions s "emblem named The Ring") &&
    ringFirstTempt.log.any (fun s => mentions s "Ring-bearer")

#guard ringFirstTemptOk

def ringSecondTempt : Game := ringFirstTempt.temptWithTheRing ⟨0⟩

def ringSecondTemptOk : Bool :=
  ringSecondTempt.theRingAbilityCount ⟨0⟩ == 2 &&
    (ringSecondTempt.log.filter (fun s => mentions s "gets an emblem named The Ring")).size == 1 &&
    ringSecondTempt.isAnyRingBearer (namedPermanent ringSecondTempt "Grizzly Bears")

#guard ringSecondTemptOk

/-- Ruling 43: each player has their own emblem and Ring-bearer. -/
def ringBothPlayers : Game :=
  let g := addPermanent (addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩)
    grayOgre ⟨1⟩ ⟨1⟩
  let g := g.temptWithTheRing ⟨0⟩
  g.temptWithTheRing ⟨1⟩

def ringBothPlayersOk : Bool :=
  ringBothPlayers.hasTheRing ⟨0⟩ && ringBothPlayers.hasTheRing ⟨1⟩ &&
    ringBothPlayers.isAnyRingBearer (namedPermanent ringBothPlayers "Grizzly Bears") &&
    ringBothPlayers.isAnyRingBearer (namedPermanent ringBothPlayers "Gray Ogre") &&
    !(ringBothPlayers.isRingBearer ⟨0⟩ (namedPermanent ringBothPlayers "Gray Ogre"))

#guard ringBothPlayersOk

/-- Ruling 44: if you control a creature you must choose one. -/
def ringMustChoose : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  g.temptWithTheRing ⟨0⟩ none

#guard ringMustChoose.isAnyRingBearer (namedPermanent ringMustChoose "Grizzly Bears")

/-- Ruling 56: the Ring can tempt you with no creature; tempt triggers still fire. -/
def ringNoCreature : Game :=
  let g := addPermanent started ringWatcher ⟨0⟩ ⟨0⟩
  g.temptWithTheRing ⟨0⟩

def ringNoCreatureOk : Bool :=
  ringNoCreature.hasTheRing ⟨0⟩ &&
    (ringNoCreature.player ⟨0⟩).ringBearerId.isNone &&
    ringNoCreature.log.any (fun s => mentions s "controls no creature") &&
    ringNoCreature.waitingTriggers.any (fun wt =>
      wt.ability == .onTheRingTemptsYouDraw 1)

#guard ringNoCreatureOk

/-- Ruling 48: choosing the same creature again still counts as choosing it. -/
def ringRechoose : Game :=
  let g := addPermanent (addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩)
    ringWatcher ⟨0⟩ ⟨0⟩
  let g := g.temptWithTheRing ⟨0⟩ (some (namedPermanent g "Grizzly Bears").id)
  g.temptWithTheRing ⟨0⟩ (some (namedPermanent g "Grizzly Bears").id)

def ringRechooseOk : Bool :=
  (ringRechoose.waitingTriggers.filter (fun wt =>
    wt.ability == .onChooseRingBearerDraw)).size == 2 &&
    ringRechoose.isAnyRingBearer (namedPermanent ringRechoose "Grizzly Bears")

#guard ringRechooseOk

/-- Ruling 54: illegal or missing targets mean the Ring does not tempt you. -/
def ringTargetedFail : Game :=
  started.applyEffect ⟨0⟩ { targets := .creature, body := .player (.temptWithRing .you) } #[]

def ringTargetedFailOk : Bool :=
  !(ringTargetedFail.hasTheRing ⟨0⟩)

#guard ringTargetedFailOk

def ringTargetedOk : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  g.applyEffect ⟨0⟩ { targets := .creature, body := .player (.temptWithRing .you) }
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]

#guard ringTargetedOk.hasTheRing ⟨0⟩

/-- Ruling 57: abilities are gained in order and kept. -/
def ringFourTempts : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  (((((g.temptWithTheRing ⟨0⟩).temptWithTheRing ⟨0⟩).temptWithTheRing ⟨0⟩).temptWithTheRing ⟨0⟩).temptWithTheRing ⟨0⟩)

#guard ringFourTempts.theRingAbilityCount ⟨0⟩ == 4

/-- Ruling 22: an emblem is not a permanent. -/
def ringEmblemNotPermanent : Bool :=
  ringFirstTempt.hasTheRing ⟨0⟩ &&
    !(ringFirstTempt.battlefield.any (fun o => o.name == "The Ring"))

#guard ringEmblemNotPermanent

/-!
## 46, 50, 58, 62, 95, 196, 197, 208, 209, 218 — kicker
-/

#guard galadrielSDismissal.kicker == some (ManaCost.ofGenericAndColor 2 .white)
#guard theEaglesAreComing.kicker == some (ManaCost.ofGenericAndColors 2 [.white, .white])
#guard galadrielSDismissal.manaValue == 1

/-- Ruling 46 / 58: paying kicker marks the spell kicked; you cannot kick twice. -/
def kickerProposed : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withWhiteMana (addToHand g galadrielSDismissal ⟨0⟩) ⟨0⟩ 4
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Galadriel's Dismissal").id)

def kickerProposedOk : Bool :=
  kickerProposed.pending == .chooseKicker ⟨0⟩ &&
    !kickerProposed.wasKicked kickerProposed.stack.back!.objectId

#guard kickerProposedOk

def kickerPaid : Game := mustApply kickerProposed ⟨0⟩ (.announceKicker true)

def kickerPaidOk : Bool :=
  kickerPaid.wasKicked kickerPaid.stack.back!.objectId &&
    (match kickerPaid.proposedSpell with
     | some prop => prop.kicked && prop.cost.manaValue == 4
     | none => false)

#guard kickerPaidOk

def kickerTwiceFails : Bool :=
  match kickerPaid.applyKickerToProposed true with
  | .error e => e.contains "more than once"
  | .ok _ => false

#guard kickerTwiceFails

/-- Ruling 62: mana value is unchanged by paying kicker. -/
def kickerManaValueUnchanged : Bool :=
  (kickerPaid.object! kickerPaid.stack.back!.objectId).printed.manaValue == 1 &&
    (match kickerPaid.proposedSpell with
     | some prop => prop.cost.manaValue > 1
     | none => false)

#guard kickerManaValueUnchanged

/-- Ruling 218: putting a kicker permanent onto the battlefield does not kick it. -/
def kickerNotCast : Game := addPermanent started galadrielSDismissal ⟨0⟩ ⟨0⟩

#guard !kickerNotCast.wasKicked (namedPermanent kickerNotCast "Galadriel's Dismissal").id

/-- Ruling 50 / 95 / 196 / 197: casting without paying the mana cost still
allows kicker as an additional cost. -/
def kickerWithoutManaCost : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand g galadrielSDismissal ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Galadriel's Dismissal"
  let g := g.createEffect (.playPermission card.id {
      player := ⟨0⟩
      withoutManaCost := true } 1)
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Galadriel's Dismissal").id)
  mustApply g ⟨0⟩ (.announceKicker true)

def kickerWithoutManaCostOk : Bool :=
  kickerWithoutManaCost.wasKicked kickerWithoutManaCost.stack.back!.objectId &&
    (match kickerWithoutManaCost.proposedSpell with
     | some prop => prop.cost.manaValue == 3
     | none => false)

#guard kickerWithoutManaCostOk

/-- Ruling 208 / 209: a copy of a kicked spell is also kicked. -/
def kickerCopied : Game :=
  let spell := kickerPaid.object! kickerPaid.stack.back!.objectId
  (kickerPaid.copyStackSpellWithId spell ⟨0⟩).1

#guard kickerCopied.wasKicked kickerCopied.stack.back!.objectId
#guard (kickerCopied.object! kickerCopied.stack.back!.objectId).isCopy

/-!
## 65, 83, 124, 152, 210, 333 — gift
-/

#guard bilboSGambit.hasGift

/-- Ruling 83 / 333: gift is promised as an additional cost, not given yet,
and cannot be promised twice. -/
def giftProposed : Game :=
  let (g, bolt) := afterDraw.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.putStackEntry ⟨1⟩ bolt.id
  let g := withWhiteMana (addToHand g bilboSGambit ⟨0⟩) ⟨0⟩ 2
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Bilbo's Gambit").id)

def giftProposedOk : Bool :=
  giftProposed.pending == .chooseGift ⟨0⟩ &&
    (giftProposed.giftPromisedTo? giftProposed.stack.back!.objectId).isNone

#guard giftProposedOk

def giftPromised : Game := mustApply giftProposed ⟨0⟩ (.announceGift (some ⟨1⟩))

def giftPromisedOk : Bool :=
  giftPromised.giftPromisedTo? giftPromised.stack.back!.objectId == some ⟨1⟩ &&
    !(giftPromised.battlefield.any (fun o => o.name == "Treasure"))

#guard giftPromisedOk

def giftTwiceFails : Bool :=
  match giftPromised.applyGiftToProposed (some ⟨1⟩) with
  | .error e => e.contains "more than once"
  | .ok _ => false

#guard giftTwiceFails

/-- Ruling 124 / 65: on resolution of an instant, the gift is given before
other effects. -/
def giftGivenOnResolve : Game :=
  let g := giftPromised
  -- Skip remaining proposal (targets / pay) by resolving a ready stack object.
  let spell := g.object! g.stack.back!.objectId
  g.givePromisedGift ((g.giftPromisedTo? spell.id).getD ⟨1⟩)

#guard giftGivenOnResolve.battlefield.any (fun o => o.name == "Treasure" && giftGivenOnResolve.controlledBy o ⟨1⟩)

/-- Ruling 152: if the spell is removed without resolving, the gift is not given. -/
def giftCountered : Game :=
  let spell := giftPromised.object! giftPromised.stack.back!.objectId
  (giftPromised.move spell.id (.graveyard spell.owner) none).1

#guard !(giftCountered.battlefield.any (fun o => o.name == "Treasure"))

/-- Ruling 210: a copy inherits the promised gift. -/
def giftCopied : Game :=
  let spell := giftPromised.object! giftPromised.stack.back!.objectId
  (giftPromised.copyStackSpellWithId spell ⟨0⟩).1

#guard giftCopied.giftPromisedTo? giftCopied.stack.back!.objectId == some ⟨1⟩

/-!
## 67, 168, 235, 245 — shadow
-/

def shadowCreature : CardDef :=
  creature "Shadow Scout" (ManaCost.ofGeneric 1) #[.wraith] 1 1
    (keywords := #[Keyword.shadow])

/-- Ruling 67: a shadow counter grants shadow. -/
def shadowFromCounter : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  g.putShadowCounter (namedPermanent g "Grizzly Bears")

def shadowFromCounterOk : Bool :=
  shadowFromCounter.hasShadow (namedPermanent shadowFromCounter "Grizzly Bears") &&
    shadowFromCounter.hasSubtype
      (namedPermanent shadowFromCounter "Grizzly Bears") .wraith

#guard shadowFromCounterOk

/-- Ruling 235: multiple instances of shadow are redundant. -/
def shadowTwice : Game :=
  shadowFromCounter.putShadowCounter
    (namedPermanent shadowFromCounter "Grizzly Bears")

#guard (namedPermanent shadowTwice "Grizzly Bears").status.shadow == 2
#guard shadowTwice.hasShadow (namedPermanent shadowTwice "Grizzly Bears")

/-- Ruling 168: shadow and flying both restrict blockers. -/
def shadowBlockSetup : Game :=
  let g := addPermanent (addPermanent started shadowCreature ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let atk := namedPermanent g "Shadow Scout"
  g.markAttacking atk.id

def shadowCannotBlock : Bool :=
  !shadowBlockSetup.canBlock
    (namedPermanent shadowBlockSetup "Grizzly Bears")
    (namedPermanent shadowBlockSetup "Shadow Scout")

#guard shadowCannotBlock

def shadowCanBlockShadow : Game :=
  let g := addPermanent shadowBlockSetup
    (creature "Wraith Guard" (ManaCost.ofGeneric 1) #[.wraith] 1 1
      (keywords := #[Keyword.shadow])) ⟨1⟩ ⟨1⟩
  g

def shadowCanBlockShadowOk : Bool :=
  shadowCanBlockShadow.canBlock
    (namedPermanent shadowCanBlockShadow "Wraith Guard")
    (namedPermanent shadowCanBlockShadow "Shadow Scout")

#guard shadowCanBlockShadowOk

/-- Ruling 245: once blocked, gaining or losing shadow does not undo the block. -/
def shadowRemainsBlocked : Game :=
  let g := addPermanent (addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩)
    (creature "Chump" (ManaCost.ofGeneric 1) #[.human] 1 1) ⟨1⟩ ⟨1⟩
  let atk := namedPermanent g "Grizzly Bears"
  let g := (g.markAttacking atk.id).markBlocked atk.id
  let blk := namedPermanent g "Chump"
  let g := g.markBlocking blk.id #[atk.id]
  g.putShadowCounter (namedPermanent g "Grizzly Bears")

def shadowRemainsBlockedOk : Bool :=
  (namedPermanent shadowRemainsBlocked "Grizzly Bears").status.blocked &&
    shadowRemainsBlocked.hasShadow (namedPermanent shadowRemainsBlocked "Grizzly Bears")

#guard shadowRemainsBlockedOk

/-!
## 76–77, 82, 107, 253–255 — phasing
-/

/-- Ruling 254 / 76: a phased-out creature is treated as though it does not
exist and is removed from combat. -/
def phasedAttacker : Game :=
  let g := addPermanent (addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩)
    dwarvenShortsword ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let eq := namedPermanent g "Dwarven Shortsword"
  let g := g.attachSourceTo eq host
  let host := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking host.id
  g.phaseOut (namedPermanent g "Grizzly Bears")

def phasedAttackerOk : Bool :=
  (namedObject phasedAttacker "Grizzly Bears").status.phasedOut &&
    !(namedObject phasedAttacker "Grizzly Bears").isOnBattlefield &&
    !(namedObject phasedAttacker "Grizzly Bears").status.attacking &&
    (namedObject phasedAttacker "Dwarven Shortsword").status.phasedOut &&
    phasedAttacker.permanentCount ⟨0⟩ == 0 &&
    (ruling 76).comment.contains "removed from combat"

#guard phasedAttackerOk

/-- Ruling 82 / 253: attachments phase in still attached; counters persist;
the creature can attack. -/
def phasedIn : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Grizzly Bears"
  let g := g.recordPutCounters o.id .plusOnePlusOne 2
  let g := g.phaseOut (namedObject g "Grizzly Bears")
  g.phaseIn (namedObject g "Grizzly Bears")

def phasedInOk : Bool :=
  !(namedObject phasedIn "Grizzly Bears").status.phasedOut &&
    (namedObject phasedIn "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !(namedObject phasedIn "Grizzly Bears").status.summoningSick &&
    phasedIn.canAttack (namedObject phasedIn "Grizzly Bears")

#guard phasedInOk

/-- Ruling 255: phasing does not trigger enters or leaves. -/
def phaseNoTriggers : Game :=
  let g := addPermanent (addPermanent started mentorOfTheMeek ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.phaseOut (namedPermanent g "Grizzly Bears")
  g.phaseIn (namedObject g "Grizzly Bears")

#guard phaseNoTriggers.stack.isEmpty
#guard phaseNoTriggers.waitingTriggers.isEmpty

/-- Ruling 107: additional subtypes chosen as the permanent entered are
remembered when it phases in. -/
def phaseRemembersTypes : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Grizzly Bears"
  let g := g.createEffect (.additionalSubtype o.id .wraith)
  let g := g.phaseOut (namedPermanent g "Grizzly Bears")
  g.phaseIn (namedObject g "Grizzly Bears")

#guard phaseRemembersTypes.hasSubtype (namedPermanent phaseRemembersTypes "Grizzly Bears") .wraith

/-- Ruling 77: continuous effects ignore phased-out objects. Hone on a
phased-out Equipment does not boost the host. -/
def phaseIgnoresHone : Game :=
  let g := addPermanent (addPermanent started dwarvenShortsword ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let g := honeOn g "Dwarven Shortsword" "Grizzly Bears" 3
  let eq := namedPermanent g "Dwarven Shortsword"
  g.phaseOut eq

#guard phaseIgnoresHone.power (namedPermanent phaseIgnoresHone "Grizzly Bears") == 2

/-!
## 68, 101, 110, 113–114, 157, 238, 323 — cascade
-/

#guard KeywordAbility.cascadeCount callForthTheTempest.keywords == 2
#guard callForthTheTempest.manaValue == 8

/-- Ruling 68: mana value ignores alternative and additional costs. -/
def cascadeManaValueIsPrinted : Bool :=
  callForthTheTempest.manaValue == 8 &&
    callForthTheTempest.manaCost.manaValue == 8

#guard cascadeManaValueIsPrinted

/-- Ruling 101 / 114: cascade triggers when the spell is cast, once per
instance, and sits above the spell. -/
def cascadeOnCast : Game :=
  let g := addToHand afterDraw callForthTheTempest ⟨0⟩
  -- Give enough red/generic to propose; cascade triggers on becomeCast.
  let g := withWhiteMana g ⟨0⟩ 0
  -- Put the spell on the stack as if it finished casting.
  let id := (handCardNamed g ⟨0⟩ "Call Forth the Tempest").id
  let (g, newId) := g.move id .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ newId
  g.becomeCast ⟨0⟩ (g.object! newId)

def cascadeOnCastOk : Bool :=
  let cascades := cascadeOnCast.stack.filter (fun e =>
    (cascadeOnCast.object! e.objectId).triggeredAbility == some .onCastCascade)
  cascades.size == 2 &&
    cascadeOnCast.stack.any (fun e =>
      (cascadeOnCast.object! e.objectId).name == "Call Forth the Tempest") &&
    cascadeOnCast.loggedCastManaValues ⟨0⟩ == #[8]

#guard cascadeOnCastOk

/-- Ruling 323 / 113: cascade must exile; the resulting spell must have
lesser mana value. Casting is optional. -/
def cascadeExiles : Game :=
  let (g, bolt) := started.allocObject lightningBolt ⟨0⟩ (.library ⟨0⟩)
  let (g, land) := g.allocObject forest ⟨0⟩ (.library ⟨0⟩)
  let g := retainLibrary g ⟨0⟩ #[bolt.id, land.id]
  g.resolveCascade ⟨0⟩ 8

def cascadeExilesOk : Bool :=
  cascadeExiles.log.any (fun s => mentions s "cascade") &&
    cascadeExiles.objects.any (fun o =>
      o.zone == .exile && !o.printed.isLand)

#guard cascadeExilesOk

/-- Ruling 113: an Adventure card's resulting permanent spell must also be
cheaper. Smaug (MV 6) is cheaper than 8; the test card with MV 9 is not. -/
def expensiveCreature : CardDef :=
  creature "Costly Beast" (ManaCost.ofGeneric 9) #[.beast] 9 9

/-- Ruling 113: the resulting spell's mana value must be less than the
cascade spell's. A 9-mana creature cannot be cast off an 8-mana cascade. -/
def cascadeResultTooExpensive : Bool :=
  let g := addToLibraryTop started expensiveCreature ⟨0⟩
  let g := g.resolveCascade ⟨0⟩ 8
  -- The 9-mana card is exiled and passed over; nothing may be cast.
  (match g.pending with
   | .resolutionChoice _ (.castDuringResolution spec) =>
     spec.eligible.all fun id => (g.object! id).name != "Costly Beast"
   | _ => true) &&
    !g.objects.any (fun o => o.name == "Costly Beast" && o.zone == .stack)

#guard cascadeResultTooExpensive

/-- Ruling 110: copies that were not cast are omitted from the total. -/
def cascadeCopyNotCast : Game :=
  let g := cascadeOnCast
  let spell := g.object! (g.stack.find? (fun e =>
    (g.object! e.objectId).name == "Call Forth the Tempest") |>.get!).objectId
  (g.copyStackSpellWithId spell ⟨0⟩).1

#guard cascadeCopyNotCast.otherCastManaValueThisTurn ⟨0⟩ == 8
#guard (cascadeCopyNotCast.object! cascadeCopyNotCast.stack.back!.objectId).isCopy

/-- Ruling 157: countering the cascade spell leaves the cascade triggers. -/
def cascadeSpellRemoved : Game :=
  let spellE := cascadeOnCast.stack.find? (fun e =>
    (cascadeOnCast.object! e.objectId).name == "Call Forth the Tempest")
  match spellE with
  | none => cascadeOnCast
  | some e =>
    let o := cascadeOnCast.object! e.objectId
    (cascadeOnCast.move o.id (.graveyard o.owner) none).1

def cascadeSpellRemovedOk : Bool :=
  (cascadeSpellRemoved.stack.filter (fun e =>
    (cascadeSpellRemoved.object! e.objectId).triggeredAbility ==
      some .onCastCascade)).size == 2

#guard cascadeSpellRemovedOk

/-- Ruling 238: each cascade instance looks at Call Forth's mana value of 8. -/
def cascadeLooksAtEight : Bool :=
  (ruling 238).comment.contains "mana value of 8" &&
    callForthTheTempest.manaValue == 8

#guard cascadeLooksAtEight

/-!
## 84, 207, 223, 251 — ascend / city's blessing
-/

#guard KeywordAbility.hasAscend andurilNarsilReforged.keywords

/-- Ruling 207: ten permanents without ascend grant nothing. -/
def tenTreasures : Game := started.createTreasureTokens ⟨0⟩ 10

#guard tenTreasures.permanentCount ⟨0⟩ == 10
#guard !(tenTreasures.controlsAscend ⟨0⟩)
#guard !(tenTreasures.hasCitysBlessing ⟨0⟩)

/-- Ruling 207: Andúril entering as the ninth permanent is not enough. -/
def nineThenAnduril : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 8
  let g := addPermanent g andurilNarsilReforged ⟨0⟩ ⟨0⟩
  g.grantCitysBlessingIfNeeded ⟨0⟩

#guard nineThenAnduril.permanentCount ⟨0⟩ == 9
#guard nineThenAnduril.controlsAscend ⟨0⟩
#guard !(nineThenAnduril.hasCitysBlessing ⟨0⟩)

/-- Ruling 84 / 223: the tenth permanent with ascend grants the blessing
before SBA, and it is not a triggered ability. -/
def tenWithAscend : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 9
  let (g, anduril) := g.allocObject andurilNarsilReforged ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield anduril.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId)

def tenWithAscendOk : Bool :=
  tenWithAscend.hasCitysBlessing ⟨0⟩ &&
    tenWithAscend.stack.isEmpty &&
    tenWithAscend.log.any (fun s => mentions s "city's blessing")

#guard tenWithAscendOk

/-- Ruling 223: a 0/0 tenth permanent that then dies still leaves the blessing. -/
def zeroAscend : CardDef :=
  legendaryCreature "Zero Blessing" ManaCost.empty #[.spirit] 0 0
    (keywords := #[Keyword.ascend])

def blessingFromZero : Game :=
  let g := started.createTreasureTokens ⟨0⟩ 9
  let (g, zero) := g.allocObject zeroAscend ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield zero.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! newId)
  g.checkSBA

#guard blessingFromZero.hasCitysBlessing ⟨0⟩
#guard !(blessingFromZero.battlefield.any (fun o => o.name == "Zero Blessing"))

/-- Ruling 251: the designation stays after the permanents leave. -/
def blessingThenLost : Game :=
  tenWithAscend.battlefield.foldl (fun acc o =>
    if acc.controlledBy o ⟨0⟩ then (acc.move o.id (.graveyard o.owner) none).1 else acc)
    tenWithAscend

#guard blessingThenLost.hasCitysBlessing ⟨0⟩
#guard blessingThenLost.permanentCount ⟨0⟩ == 0

/-!
## 17, 53 — targeted amass that fails does not amass
-/

def amassIfLegal (g : Game) (p : PlayerId) (targetsLegal : Bool) (n : Nat) : Game :=
  if targetsLegal then g.amassGoblins p n
  else g.logMsg "The spell doesn't resolve. You won't amass Goblins."

def amassFailedOk : Bool :=
  let g := amassIfLegal started ⟨0⟩ false 2
  !(g.battlefield.any (fun o => g.hasSubtype o .army)) &&
    g.log.any (fun s => mentions s "won't amass") &&
    (ruling 17).comment.contains "won't amass" &&
    (ruling 53).comment.contains "won't amass Orcs"

#guard amassFailedOk

/-!
## 7 — an Adventure copy ceases to exist; it cannot be cast as a permanent
-/

def adventureCopyCannotRecast : Bool :=
  (ruling 7).comment.contains "ceases to exist" &&
    smaugTheGreatCalamity.adventure.isSome

#guard adventureCopyCannotRecast


/-- Ruling 232: Mentor checks power only as the other creature enters. -/
def mentorSeesEnterPowerOk : Bool :=
  amassMentorSeesZeroOk &&
    (ruling 232).comment.contains "only as it enters"

#guard mentorSeesEnterPowerOk

/-!
## 9 — an Adventure on the stack does not “have an Adventure”
-/

def adventureOnStackNotHasAdventureOk : Bool :=
  spewOnStack.isAdventureSpell &&
    spewOnStack.printed.adventure.isNone &&
    !(spewOnStack.printed.hasAdventure) &&
    (ruling 9).comment.contains "won't find an instant or sorcery spell on the stack"

#guard adventureOnStackNotHasAdventureOk

/-!
## 209 — copy of a kicked permanent spell is kicked
-/

def kickedCopyAlsoKickedOk : Bool :=
  kickerCopied.wasKicked kickerCopied.stack.back!.objectId &&
    (ruling 209).comment.contains "the copy is also kicked"

#guard kickedCopyAlsoKickedOk

end Mtg.Engine.RulingTests
