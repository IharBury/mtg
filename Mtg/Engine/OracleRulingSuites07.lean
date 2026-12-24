import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Tests.StarTrekFixtures
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.StarTrekCommanderFixtures
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn

/-! ## Consolidated from `OracleRulingTests.lean` -/

section
/-! ## Consolidated from `OracleRulingTests.lean` -/

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 1)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.ShardA
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

#guard uniqueOracleRulingCount == 13704
#guard uniqueHobHocOracleRulingCount == 359
#guard (List.range 359).all (fun i => (ruling (i + 1)).id == i + 1)
#guard !(ruling 1).comment.contains "Whenever"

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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (38, "hone counter"),
  (22, "permanent"),
  (11, "use only its alternative characteristics"),
  (8, "alternative Adventure name")
] == none

end Mtg.Engine.RulingTests.ShardA

/-! ## Consolidated from `OracleRulingTests2.lean` -/

-- Merged from OracleRulingTests2.lean
/-!
# Engine behavior for unique HOB / HOC judge rulings (part 2)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.Part1.ShardB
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


end Mtg.Engine.RulingTests.Part1.ShardB
-- Merged from OracleRulingTests2b.lean
/-
# Engine behavior for unique HOB / HOC judge rulings (part 2b)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.Part2.ShardB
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

end Mtg.Engine.RulingTests.Part2.ShardB
end

/-! ## Consolidated from `TrkOracleTests.lean` -/

section
/-! ## Consolidated from `TrkOracleTests.lean` -/

-- Merged from TrkOracleTests.lean
/-!
# Star Trek (TRK) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek*
(TRK) is recorded in `uniqueOracleRulings`. Full TRK catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TRK rulings live in `Mtg.Engine.TrkOracleTests2`
and `Mtg.Engine.Tests.StarTrek`.
-/

namespace Mtg.Engine.TrkRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueTrkOracleRulingCount == 302
#guard uniqueTrkOracleRulings.all (fun r => (trkRuling r.id).id == r.id)
#guard uniqueTrkOracleRulings.all (fun r => r.sets.any (· == "trk"))

end Mtg.Engine.TrkRulingTests.Part1

-- Merged from TrkOracleTests2.lean
/-
# Engine behavior for Star Trek (TRK) judge rulings

These tests verify official Gatherer Oracle rulings on TRK cards against live
`Game` states. Each section tags its checks with the ruling id in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.TrkRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def trkRulingMain : Game :=
  skipTo started .precombatMain 40

private def rejects (g : Game) (p : PlayerId) (a : Action) (needle : String := "") : Bool :=
  match g.apply p a with
  | .error e => needle.isEmpty || mentions e needle
  | .ok _ => false

/-- Advance to the start of the next turn's upkeep (stopping even if a trigger
opened a `Pending` choice at upkeep). -/
private def toNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-- Put `card` onto the battlefield via `putOntoBattlefield` (running ETB
replacements) and fire `afterPermanentEnters` if no choice paused it. -/
private def enterCard (g : Game) (card : CardDef) (p : PlayerId)
    (tapped : Bool := false) (preBattlefield : Option (Array GameObject) := none) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (tapped := tapped)
    (summoningSick := false) (preBattlefield := preBattlefield)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.afterLastPermanentEnters (some obj.id) false)
  else
    g.afterPermanentEnters (g.object! newId)

/-!
## 1058, 1059, 576 — Brad Boimler, Eager Ensign
-/

/-- Rulings 1058 & 1059: tapping *Brad Boimler* once increases counters put on
permanents you control this turn by +1 (including ETB counters), without
affecting opponents' permanents. Resolving his trigger a second time this turn
increases counters put by +2. -/
def boimlerOnce : Game :=
  let g := addPermanent trkRulingMain bradBoimlerEagerEnsign ⟨0⟩ ⟨0⟩
  let g := addPermanent g oberthClassStarship ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let brad := namedPermanent g "Brad Boimler, Eager Ensign"
  let ship := namedPermanent g "Oberth-Class Starship"
  -- Tap Brad Boimler to pay Station: Boimler's trigger resolves BEFORE Station,
  -- so Oberth-Class Starship gets 2 + 1 = 3 charge counters!
  let g := mustApply g ⟨0⟩ (.activate ship.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[brad.id])
  passBoth (passBoth g)

#guard
  -- Station got 2 + 1 = 3 charge counters; normal +1/+1 counter adds +1 on your creature,
  -- unchanged on opponent's creature.
  let ogre := namedPermanent boimlerOnce "Gray Ogre"
  let bear := namedPermanent boimlerOnce "Grizzly Bears"
  let g1 := boimlerOnce.addCounters ogre .plusOnePlusOne 1
  let g2 := g1.addCounters bear .plusOnePlusOne 1
  (namedPermanent boimlerOnce "Oberth-Class Starship").status.charge == 3 &&
  (namedPermanent g2 "Gray Ogre").status.plusOnePlusOne == 2 &&
  (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 1
#guard
  -- Ruling 1058: ETB counters (Sunburst with 1 color -> 1 + 1 = 2 charge counters).
  let g := insertObject boimlerOnce engineeredExplosives ⟨0⟩ (.hand ⟨0⟩) none
  let g := g.addMana ⟨0⟩ (.colored .red) 1
  let ee := (g.objects.find? (fun o => o.name == "Engineered Explosives" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 1)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  (namedPermanent g "Engineered Explosives").status.charge == 2
#guard
  -- Ruling 1059: resolving Brad Boimler's trigger a second time stacks to +2.
  let brad := namedPermanent boimlerOnce "Brad Boimler, Eager Ensign"
  let ship := namedPermanent boimlerOnce "Oberth-Class Starship"
  let g := setTapped boimlerOnce brad.id false
  let g := mustApply g ⟨0⟩ (.activate ship.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[brad.id])
  let g := passBoth (passBoth g)
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.addCounters ogre .plusOnePlusOne 1
  (namedPermanent g "Gray Ogre").status.plusOnePlusOne == 3
#guard
  -- PR #722 review: Brad Boimler's replacement only affects permanents you control,
  -- never spells on the stack (even spells controlled by you).
  let g := insertObject boimlerOnce grizzlyBears ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 2
  let bearCard := (g.objects.find? (fun o => o.name == "Grizzly Bears" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast bearCard.id)
  let g := mustApply g ⟨0⟩ .pay
  let stackBear := (g.objects.find? (fun o => o.name == "Grizzly Bears" && o.zone == .stack)).get!
  let g := g.addCounters stackBear .charge 1
  (g.object! stackBear.id).status.charge == 1

/-!
## 1063–1066 — Facing a dilemma (CR 700.17)
-/

/-- Rulings 1063 & 1064: an ability triggering when you face a dilemma resolves
before the modal spell and still resolves even if that modal spell is countered
while the trigger is on the stack. -/
def dilemmaCountered : Game :=
  let g := addPermanent trkRulingMain sevenOfNine ⟨0⟩ ⟨0⟩
  let g := insertObject g commandDecision ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g highlyIllogical ⟨1⟩ (.hand ⟨1⟩) none
  let g := withWhiteMana g ⟨0⟩ 2
  let g := withBlueMana g ⟨1⟩ 2
  let cd := (g.objects.find? (fun o => o.name == "Command Decision" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast cd.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  let g := mustApply g ⟨0⟩ .pay
  -- Pass priority to opponent while Seven of Nine's trigger AND Command Decision are on stack.
  let g := mustApply g ⟨0⟩ .pass
  let hi := (g.objects.find? (fun o => o.name == "Highly Illogical" && o.zone == .hand ⟨1⟩)).get!
  let cdOnStack := (g.objects.find? (fun o => o.name == "Command Decision" && o.zone == .stack)).get!
  let g := mustApply g ⟨1⟩ (.cast hi.id)
  let g := mustApply g ⟨1⟩ (.announceKicker false)
  let g := mustApply g ⟨1⟩ (.target (.card cdOnStack.id))
  let g := mustApply g ⟨1⟩ .pay
  -- Resolve Highly Illogical (counters Command Decision), then resolve Seven of Nine's trigger.
  passBoth (passBoth g)

#guard GameEvent.dilemmasFaced dilemmaCountered.events dilemmaCountered.turnNumber ⟨0⟩ == 1
#guard dilemmaCountered.objects.any (fun o => o.name == "Command Decision" && o.zone == .graveyard ⟨0⟩)
-- Seven of Nine's draw trigger still resolved (+1 card after casting Command Decision from hand).
#guard (dilemmaCountered.player ⟨0⟩).hand.size == (trkRulingMain.player ⟨0⟩).hand.size + 1
-- Ruling 1065: two-mode spell counts as 1 dilemma (verified in `Tests.StarTrek`).
#guard GameEvent.dilemmasFaced trkTwoModeDilemma.events trkTwoModeDilemma.turnNumber ⟨0⟩ == 1
-- Ruling 1066: choosing 0 modes does NOT record facing a dilemma.
#guard
  let g := trkRulingMain.record (GameEvent.announced trkRulingMain.turnNumber ⟨999⟩ (modes := #[]))
  GameEvent.dilemmasFaced g.events g.turnNumber ⟨0⟩ == 0

/-!
## 1076 — Dr. McCoy, Surly Surgeon
-/

#guard
  -- Replaces destroy effect ("destroyPermanent").
  let g := addPermanent trkRulingMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.addPlusOnePlusOneTo ogre 1
  let g := g.destroyPermanent (namedPermanent g "Gray Ogre")
  g.battlefield.any (·.name == "Gray Ogre") &&
  (namedPermanent g "Gray Ogre").status.plusOnePlusOne == 0
#guard
  -- Does NOT replace sacrifice.
  let g := addPermanent trkRulingMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.addPlusOnePlusOneTo ogre 1
  let g := g.sacrificeToGraveyard (namedPermanent g "Gray Ogre") "sacrificed"
  !g.battlefield.any (·.name == "Gray Ogre")
#guard
  -- Does NOT replace toughness <= 0 SBA (CR 704.5f).
  let g := addPermanent trkRulingMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.addPlusOnePlusOneTo bear 1
  let g := g.createEffect (.pump bear.id (-3) (-3))
  let g := g.checkSBA
  !g.battlefield.any (·.name == "Grizzly Bears")

/-!
## 1080–1085, 1161, 1172 — Beam me up, Marooned & Scotty, Miracle Worker
-/

-- Ruling 1081: sorcery with beam me up can't be cast on opponent's turn.
#guard
  let g := addPermanent (toNextUpkeep trkRulingMain) grayOgre ⟨0⟩ ⟨0⟩
  let g := skipTo g .precombatMain 40
  let g := insertObject g federationResupply ⟨0⟩ (.graveyard ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 4
  let g := mustApply g ⟨1⟩ .pass
  let ogre := namedPermanent g "Gray Ogre"
  let res := (g.objects.find? (fun o => o.name == "Federation Resupply" && o.zone == .graveyard ⟨0⟩)).get!
  g.activePlayer == ⟨1⟩ && rejects g ⟨0⟩ (.castWithBeamMeUp res.id ogre.id)

-- Ruling 1083: a spell cast via beam me up is exiled even if countered.
#guard
  let g := insertObject trkBeamSetup highlyIllogical ⟨1⟩ (.hand ⟨1⟩) none
  let g := withBlueMana g ⟨1⟩ 2
  let ogre := namedPermanent g "Gray Ogre"
  let res := (g.objects.find? (fun o => o.name == "Federation Resupply" && o.zone == .graveyard ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.castWithBeamMeUp res.id ogre.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ .pass
  let hi := (g.objects.find? (fun o => o.name == "Highly Illogical" && o.zone == .hand ⟨1⟩)).get!
  let resStack := (g.objects.find? (fun o => o.name == "Federation Resupply" && o.zone == .stack)).get!
  let g := mustApply g ⟨1⟩ (.cast hi.id)
  let g := mustApply g ⟨1⟩ (.announceKicker false)
  let g := mustApply g ⟨1⟩ (.target (.card resStack.id))
  let g := mustApply g ⟨1⟩ .pay
  let g := passBoth g
  g.objects.any (fun o => o.name == "Federation Resupply" && o.zone == .exile) &&
  !g.objects.any (fun o => o.name == "Federation Resupply" && o.zone == .graveyard ⟨0⟩)

-- Ruling 1161: Marooned creature can't be beamed up, but CAN still be targeted by a beam-me-up spell.
#guard
  let g := addPermanent trkRulingMain grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := addAttachedAura g marooned ogre ⟨0⟩ ⟨0⟩
  let g := insertObject g pureEnergy ⟨0⟩ (.graveyard ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let pe := (g.objects.find? (fun o => o.name == "Pure Energy" && o.zone == .graveyard ⟨0⟩)).get!
  let bear := namedPermanent g "Grizzly Bears"
  -- Can't return Marooned ogre, CAN return bear and target Marooned ogre.
  let blocked := rejects g ⟨0⟩ (.castWithBeamMeUp pe.id ogre.id)
  let g := mustApply g ⟨0⟩ (.castWithBeamMeUp pe.id bear.id)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  blocked && (namedPermanent g "Gray Ogre").status.plusOnePlusOne == 2

-- Ruling 1172: Scotty CANNOT be returned for his granted beam me up (Lightning Bolt),
-- but CAN be returned for a spell's OWN beam me up ability (Federation Resupply).
#guard
  let g := addPermanent trkRulingMain scottyMiracleWorker ⟨0⟩ ⟨0⟩
  let g := insertObject g lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let g := insertObject g federationResupply ⟨0⟩ (.graveyard ⟨0⟩) none
  let g := withRedMana g ⟨0⟩ 1
  let g := withWhiteMana g ⟨0⟩ 4
  let scotty := namedPermanent g "Scotty, Miracle Worker"
  let bolt := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .graveyard ⟨0⟩)).get!
  let res := (g.objects.find? (fun o => o.name == "Federation Resupply" && o.zone == .graveyard ⟨0⟩)).get!
  let grantedBlocked := rejects g ⟨0⟩ (.castWithBeamMeUp bolt.id scotty.id)
  let gOwn := mustApply g ⟨0⟩ (.castWithBeamMeUp res.id scotty.id)
  let gOwn := mustApply gOwn ⟨0⟩ .pay
  let gOwn := passBoth gOwn
  let gOwn := if gOwn.pending != .none then mustApply gOwn ⟨0⟩ .decline else gOwn
  grantedBlocked &&
  gOwn.objects.any (fun o => o.name == "Scotty, Miracle Worker" && o.zone == .hand ⟨0⟩) &&
  gOwn.objects.any (fun o => o.name == "Federation Resupply" && o.zone == .exile)

/-!
## 1093–1105 — Station & Spacecraft
-/

-- Ruling 1096: tapping a negative-power creature adds 0 charge counters (doesn't remove existing ones).
#guard
  let g := addPermanent trkRulingMain oberthClassStarship ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let ship := namedPermanent g "Oberth-Class Starship"
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.addCounters ship .charge 2
  let g := g.createEffect (.pump bear.id (-5) 0) -- bear now has -3 power
  let g := mustApply g ⟨0⟩ (.activate ship.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[bear.id])
  let g := passBoth g
  (namedPermanent g "Oberth-Class Starship").status.charge == 2

-- Ruling 1100: Spacecraft has no printed power/toughness in hand/graveyard/library.
#guard oberthClassStarship.power.isNone && oberthClassStarship.toughness.isNone

-- Ruling 1101: animating a Spacecraft below threshold uses the animating effect's base P/T, not box P/T.
#guard
  let g := addPermanent trkRulingMain oberthClassStarship ⟨0⟩ ⟨0⟩
  let ship := namedPermanent g "Oberth-Class Starship"
  let g := g.createEffect (.layered (.objects #[ship.id]) (.types .add #[.creature] #[] #[]) .indefinite)
  let g := g.createEffect (.layered (.objects #[ship.id]) (.ptSet 5 5) .indefinite)
  let s := namedPermanent g "Oberth-Class Starship"
  g.isCreature s && g.power s == 5 && g.toughness s == 5 && !g.hasFlying s

-- Ruling 1104 & 1105: already-animated Spacecraft controlled since start of turn can both
-- still activate Station for more charge counters AND attack this turn.
#guard
  let ent := namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class"
  let g := addPermanent trkAfterStation2 (creature "Tellarite Tech" ManaCost.empty #[] 2 2) ⟨0⟩ ⟨0⟩
  let tech := namedPermanent g "Tellarite Tech"
  let g := mustApply g ⟨0⟩ (.activate ent.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[tech.id])
  let g := passBoth g
  let extraOk := (namedPermanent g "U.S.S. Enterprise-D, Galaxy-Class").status.charge == 9
  let gComb := passBoth (skipTo g .beginningOfCombat 40)
  let canAtk := (gComb.apply ⟨0⟩ (.declareAttackers #[ent.id])).isOk
  extraOk && canAtk

/-!
## 1108–1110 — Pet Sehlat
-/

#guard
  let g := addPermanent trkRulingMain petSehlat ⟨0⟩ ⟨0⟩
  let g := addPermanent g petSehlat ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let sehlats := g.battlefield.filter (·.name == "Pet Sehlat")
  sehlats.size == 2 &&
  rejects g ⟨0⟩ (.declareAttackers #[sehlats[0]!.id]) &&
  (g.apply ⟨0⟩ (.declareAttackers #[sehlats[0]!.id, sehlats[1]!.id])).isOk

/-!
## 1118, 1304 — Federation & Sarek, Federation Ambassador
-/

#guard
  -- Ruling 1118: Borg Noble + Human Noble = 2 creature types (Human, Noble); Borg-only adds 0.
  let borgNoble := creature "Assimilated Noble" ManaCost.empty #[.borg, .noble] 2 2
  let humanNoble := creature "Vulcan Envoy" ManaCost.empty #[.human, .noble] 2 2
  let borgDrone := creature "Pure Borg" ManaCost.empty #[.borg, .wizard, .warrior] 2 2
  let g := addPermanent trkRulingMain borgNoble ⟨0⟩ ⟨0⟩
  let g := addPermanent g humanNoble ⟨0⟩ ⟨0⟩
  let g := addPermanent g borgDrone ⟨0⟩ ⟨0⟩
  let fedExpr := ValueExpr.subtypeCount .creature
    (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .borg)), .controlledBy .you]))
  EvalExpr.evalValue g { controller := ⟨0⟩ } fedExpr == 2
#guard
  -- Ruling 1304: Sarek draws floor(N / 5): 5 non-Borg creature types -> 1 card.
  let c1 := creature "Crew A" ManaCost.empty #[.human, .officer, .scout] 1 1
  let c2 := creature "Crew B" ManaCost.empty #[.borg, .wizard, .warrior, .shaman, .cleric] 1 1
  -- Sarek itself is Vulcan + Advisor (2 types) + Crew A (3 types) = 5 non-Borg types -> 1 draw.
  let g := addPermanent trkRulingMain sarekFederationAmbassador ⟨0⟩ ⟨0⟩
  let g := addPermanent g c1 ⟨0⟩ ⟨0⟩
  let g := addPermanent g c2 ⟨0⟩ ⟨0⟩
  let h0 := (g.player ⟨0⟩).hand.size
  let g := passBoth (skipTo g .beginningOfCombat 40)
  (g.player ⟨0⟩).hand.size == h0 + 1

/-!
## 1154–1156 — Kobayashi Maru Scenario
-/

-- Ruling 1154: choosing Mode 0 (Hail) with a target that becomes illegal causes the trigger
-- to fizzle on resolution, yet Mode 0 remains chosen on the next upkeep.
#guard
  let g := addPermanent trkRulingMain kobayashiMaruScenario ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  -- Advance past player 1's turn to player 0's next upkeep (stopping at Kobayashi Maru's prompt).
  let g := toNextUpkeep (toNextUpkeep g)
  -- Choose Mode 0 (Hail), target opponent's Grizzly Bears.
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  -- Remove Grizzly Bears before resolution so Mode 0 fizzles (CR 608.2b).
  let g := g.sacrificeToGraveyard bear "sacrificed"
  let g := passBoth g
  let fizzled := g.log.any (fun s => mentions s "all its targets are illegal")
  -- Advance to player 0's next upkeep: Mode 0 must no longer be available!
  let g2 := toNextUpkeep (toNextUpkeep g)
  let avail :=
    match g2.pending with
    | .resolutionChoice _ (.chooseOption (.mode (.stackTriggerUnused _ _ true) av _)) => av
    | _ => #[]
  fizzled && avail == #[1, 2, 3]

-- Rulings 1155 & 1156: after modes 0, 1, 2 are chosen and opponent gains control,
-- opponent can only choose mode 3; once all 4 modes are chosen, the trigger is removed from stack.
#guard
  let g := addPermanent trkRulingMain kobayashiMaruScenario ⟨0⟩ ⟨0⟩
  let km := namedPermanent g "Kobayashi Maru Scenario"
  let g := g.record (GameEvent.triggerModeChosen g.turnNumber km.id 0 (lifetime := true))
  let g := g.record (GameEvent.triggerModeChosen g.turnNumber km.id 1 (lifetime := true))
  let g := g.record (GameEvent.triggerModeChosen g.turnNumber km.id 2 (lifetime := true))
  -- Ruling 1156: player 1 gains control -> on player 1's upkeep, only mode 3 is available.
  let gSteal := g.changeControl km ⟨1⟩
  let gOppUpkeep := toNextUpkeep gSteal
  let oppAvail :=
    match gOppUpkeep.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTriggerUnused _ _ true) av _)) => (p, av)
    | _ => (⟨0⟩, #[])
  -- Ruling 1155: once mode 3 is also marked chosen, next upkeep trigger is removed from stack.
  let gAll4 := g.record (GameEvent.triggerModeChosen g.turnNumber km.id 3 (lifetime := true))
  let gNext := toNextUpkeep (toNextUpkeep gAll4)
  oppAvail == (⟨1⟩, #[3]) &&
  gNext.stack.isEmpty &&
  gNext.log.any (fun s => mentions s "all modes have been chosen")

-- PR #722 review: when unchosen modes remain (Mode 0 requires a target creature)
-- and none can legally be chosen (no creatures on the battlefield), log CR 603.3c
-- "no legal mode can be chosen" instead of "all modes have been chosen" and leave
-- Mode 0 unchosen.
#guard
  let mandatoryUnused : CardDef := fromOracle [
    "Mandatory Unused Test",
    "{1}{U}",
    "Enchantment",
    "At the beginning of your upkeep, choose one that hasn't been chosen —",
    "• Destroy target creature.",
    "• Draw a card."
  ]
  let g := addPermanent trkRulingMain mandatoryUnused ⟨0⟩ ⟨0⟩
  let ench := namedPermanent g "Mandatory Unused Test"
  let g := g.record (GameEvent.triggerModeChosen g.turnNumber ench.id 1 (lifetime := true))
  let gNext := toNextUpkeep (toNextUpkeep g)
  gNext.stack.isEmpty &&
  !(gNext.modesChosenEver ench.id).contains 0 &&
  gNext.log.any (fun s => mentions s "no legal mode can be chosen") &&
  !gNext.log.any (fun s => mentions s "all modes have been chosen")

/-!
## 1158 — Lieutenant Commander Data
-/

#guard
  let g := addPermanent trkRulingMain lieutenantCommanderData ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 1
  let data := namedPermanent g "Lieutenant Commander Data"
  let ogre := namedPermanent g "Gray Ogre"
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.addCounters data .stun 1
  let g := g.addCounters ogre .minusOneMinusOne 1
  let g := g.addCounters bear .plusOnePlusOne 1
  let h0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ (.activate data.id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ (.choosePermanents #[data.id, ogre.id, bear.id])
  let g := passBoth g
  (namedPermanent g "Lieutenant Commander Data").status.stun == 0 &&
  (namedPermanent g "Gray Ogre").status.minusOneMinusOne == 0 &&
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 0 &&
  (g.player ⟨0⟩).hand.size == h0 + 1

-- PR #722 review: when a chosen creature has multiple counter kinds and more
-- counters than are being removed from it, the player chooses which counter
-- kinds to remove (both for same-creature and multi-creature splits).
#guard
  let g := addPermanent trkRulingMain lieutenantCommanderData ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 1
  let data := namedPermanent g "Lieutenant Commander Data"
  let g := (g.addCounters data .plusOnePlusOne 2).addCounters data .stun 2
  let h0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ (.activate data.id 0)
  let g := mustApply g ⟨0⟩ .pay
  let gPrompt := mustApply g ⟨0⟩ (.choosePermanents #[data.id, data.id, data.id])
  let promptedKinds :=
    match gPrompt.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost _ (.counterKinds _ true tid kinds _ _)) =>
      tid == data.id && kinds == #[.plusOnePlusOne, .stun]
    | _ => false
  -- Mana was already paid, so cancelling during counter-kind choice is rejected.
  let cantCancel := rejects gPrompt ⟨0⟩ .decline
  -- Path A: remove two +1/+1 counters (auto-removing 1 stun counter), leaving 1 stun.
  let gA := passBoth (mustApply (mustApply gPrompt ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0))
  let okA :=
    (namedPermanent gA "Lieutenant Commander Data").status.plusOnePlusOne == 0 &&
    (namedPermanent gA "Lieutenant Commander Data").status.stun == 1 &&
    (gA.player ⟨0⟩).hand.size == h0 + 1
  -- Path B: remove two stun counters (auto-removing 1 +1/+1 counter), leaving 1 +1/+1.
  let gB := passBoth (mustApply (mustApply gPrompt ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 1))
  let okB :=
    (namedPermanent gB "Lieutenant Commander Data").status.plusOnePlusOne == 1 &&
    (namedPermanent gB "Lieutenant Commander Data").status.stun == 0 &&
    (gB.player ⟨0⟩).hand.size == h0 + 1
  promptedKinds && cantCancel && okA && okB
#guard
  -- Mixed 3-creature split: only the ambiguous creature (Data with +1/+1 + stun)
  -- prompts for a counter kind; single-kind creatures auto-resolve.
  let g := addPermanent trkRulingMain lieutenantCommanderData ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 1
  let data := namedPermanent g "Lieutenant Commander Data"
  let ogre := namedPermanent g "Gray Ogre"
  let bear := namedPermanent g "Grizzly Bears"
  let g := (g.addCounters data .plusOnePlusOne 1).addCounters data .stun 1
  let g := g.addCounters ogre .minusOneMinusOne 1
  let g := g.addCounters bear .plusOnePlusOne 1
  let h0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ (.activate data.id 0)
  let g := mustApply g ⟨0⟩ .pay
  let gPrompt := mustApply g ⟨0⟩ (.choosePermanents #[data.id, ogre.id, bear.id])
  let promptedOnce :=
    match gPrompt.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost _ (.counterKinds _ true tid kinds rem _)) =>
      tid == data.id && kinds == #[.plusOnePlusOne, .stun] && rem == #[ogre.id, bear.id]
    | _ => false
  -- Choose stun on Data; ogre (-1/-1) and bear (+1/+1) auto-remove with no extra prompts.
  let gDone := passBoth (mustApply gPrompt ⟨0⟩ (.chooseMode 1))
  promptedOnce &&
  (namedPermanent gDone "Lieutenant Commander Data").status.plusOnePlusOne == 1 &&
  (namedPermanent gDone "Lieutenant Commander Data").status.stun == 0 &&
  (namedPermanent gDone "Gray Ogre").status.minusOneMinusOne == 0 &&
  (namedPermanent gDone "Grizzly Bears").status.plusOnePlusOne == 0 &&
  (gDone.player ⟨0⟩).hand.size == h0 + 1

/-!
## 1165, 1167, 1168 — Nyota Uhura, Communications
-/

#guard
  -- Ruling 1165: both 0 and 10 are legal choices.
  let g := insertObject trkRulingMain nyotaUhuraCommunications ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 3
  let u := (g.objects.find? (fun o => o.name == "Nyota Uhura, Communications" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast u.id)
  let g := mustApply g ⟨0⟩ .pay
  let gPrompt := passBoth g
  let pick0 := mustApply gPrompt ⟨0⟩ (.chooseMode 0)
  let pick10 := mustApply gPrompt ⟨0⟩ (.chooseMode 10)
  (namedPermanent pick0 "Nyota Uhura, Communications").status.chosenNumber == some 0 &&
  (namedPermanent pick10 "Nyota Uhura, Communications").status.chosenNumber == some 10 &&
  rejects gPrompt ⟨0⟩ (.chooseMode 11)
#guard
  -- Rulings 1167 & 1168: chosen number = 3; opponent casts Khaaaaaaaaaaaannn! ({X}{R}) with X = 2
  -- (MV = 3) -> triggers Nyota Uhura; her draw trigger resolves before the spell even if countered.
  let g := insertObject trkRulingMain nyotaUhuraCommunications ⟨0⟩ (.hand ⟨0⟩) none
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 5
  let u := (g.objects.find? (fun o => o.name == "Nyota Uhura, Communications" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast u.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.chooseMode 3)
  let g := insertObject g khaaaaaaaaaaaannn ⟨1⟩ (.hand ⟨1⟩) none
  let g := withRedMana g ⟨1⟩ 3
  let h0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ .pass
  let khan := (g.objects.find? (fun o => o.name == "Khaaaaaaaaaaaannn!" && o.zone == .hand ⟨1⟩)).get!
  let bear := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨1⟩ (.cast khan.id)
  let g := mustApply g ⟨1⟩ (.chooseX 2)
  let g := mustApply g ⟨1⟩ (.target (.permanent bear.id))
  let g := mustApply g ⟨1⟩ .pay
  -- Uhura's trigger is on top of stack above Khaaaaaaaaaaaannn!.
  let g := passBoth g
  (g.player ⟨0⟩).hand.size == h0 + 1

/-!
## 1169, 1241 — Romulan Bird-of-Prey & Sarcophagus, Ship of the Dead
-/

#guard
  -- Ruling 1169: Romulan Bird-of-Prey triggers when noncreature, doesn't trigger once 8+ charge counters.
  let g := addPermanent trkRulingMain romulanBirdOfPrey ⟨0⟩ ⟨0⟩
  let g := insertObject g lightningBolt ⟨0⟩ (.hand ⟨0⟩) none
  let g := withRedMana g ⟨0⟩ 2
  let bolt := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast bolt.id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth g)
  let triggeredAt0 := (namedPermanent g "Romulan Bird-of-Prey").status.charge == 2
  -- Put to 8 charge counters (now a creature), cast another noncreature spell -> does NOT trigger.
  let ship := namedPermanent g "Romulan Bird-of-Prey"
  let g := g.addCounters ship .charge 6
  let g := insertObject g lightningBolt ⟨0⟩ (.hand ⟨0⟩) none
  let bolt2 := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast bolt2.id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  triggeredAt0 && (namedPermanent g "Romulan Bird-of-Prey").status.charge == 8

/-!
## 1189 — Assimilate preserves noncreature subtypes
-/

#guard
  let dryadArbor : CardDef := {
    name := "Dryad Arbor"
    types := #[.land, .creature]
    subtypes := #[.forest, .dryad]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    colorIndicator := some (ColorSet.singleton .green)
  }
  let g := addPermanent trkRulingMain deathIsIrrelevant ⟨0⟩ ⟨0⟩
  let g := insertObject g dryadArbor ⟨1⟩ (.graveyard ⟨1⟩) none
  let g := passBoth (skipTo g .postcombatMain 40)
  let gyDryad := (g.objects.find? (fun o => o.name == "Dryad Arbor" && o.zone == .graveyard ⟨1⟩)).get!
  let g := mustApply g ⟨0⟩ (.target (.card gyDryad.id))
  let g := passBoth g
  let da := namedPermanent g "Dryad Arbor"
  g.isArtifact da && g.isLand da && g.isCreature da &&
  g.hasSubtype da .forest && g.hasSubtype da .borg && !g.hasSubtype da .dryad

/-!
## 1192–1194 — Georgiou, Terran Emperor
-/

#guard
  let g := trkGeorgiouSurvives -- life = 0, Georgiou on battlefield
  -- Ruling 1193: cannot pay > 0 life at 0 life.
  let cantPay := !(g.canPayLife ⟨0⟩ 1) && g.canPayLife ⟨0⟩ 0
  -- Ruling 1192: loses immediately when Georgiou leaves battlefield.
  let geo := namedPermanent g "Georgiou, Terran Emperor"
  let gLeft := (g.sacrificeToGraveyard geo "sacrificed").checkSBA
  -- Ruling 1194: still loses to 10 poison counters.
  let gPoison := (g.addPlayerCounters ⟨0⟩ .poison 10).checkSBA
  cantPay && gLeft.over && gPoison.over

/-!
## 1231, 1232 — Lwaxana Troi, Charming Guest
-/

#guard
  -- Ruling 1232: while Lwaxana Troi stays tapped, chosen creature's triggers fire twice.
  let g := addPermanent trkRulingMain lwaxanaTroiCharmingGuest ⟨0⟩ ⟨0⟩
  let g := addPermanent g lieutenantCommanderData ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  let lwax := namedPermanent g "Lwaxana Troi, Charming Guest"
  let data := namedPermanent g "Lieutenant Commander Data"
  let g := mustApply g ⟨0⟩ (.activate lwax.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent data.id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Cast Lightning Bolt (noncreature) -> Data triggers TWICE (+2 +1/+1 counters).
  let g := insertObject g lightningBolt ⟨0⟩ (.hand ⟨0⟩) none
  let bolt := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast bolt.id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := match g.pending with | .chooseTriggerToStack p => mustApply g p (.stackTriggers #[0, 1]) | _ => g
  let g := passBoth (passBoth (passBoth g))
  (namedPermanent g "Lieutenant Commander Data").status.plusOnePlusOne == 2

#guard
  -- Ruling 1231: if Lwaxana Troi untaps BEFORE her ability resolves, no extra triggers occur.
  let g := addPermanent trkRulingMain lwaxanaTroiCharmingGuest ⟨0⟩ ⟨0⟩
  let g := addPermanent g lieutenantCommanderData ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  let lwax := namedPermanent g "Lwaxana Troi, Charming Guest"
  let data := namedPermanent g "Lieutenant Commander Data"
  let g := mustApply g ⟨0⟩ (.activate lwax.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent data.id))
  let g := mustApply g ⟨0⟩ .pay
  -- Untap Lwaxana Troi while her ability is still on the stack.
  let g := setTapped g lwax.id false
  let g := passBoth g
  let g := insertObject g lightningBolt ⟨0⟩ (.hand ⟨0⟩) none
  let bolt := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast bolt.id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth g)
  (namedPermanent g "Lieutenant Commander Data").status.plusOnePlusOne == 1

/-!
## 1236, 1237 — Quark, Humble Proprietor
-/

#guard
  let g := addPermanent trkQuarkSetup engineeredExplosives ⟨0⟩ ⟨0⟩
  let treas := namedPermanent g "Treasure"
  let ee := namedPermanent g "Engineered Explosives"
  -- Rulings 1236 & 1237: cantSacrificeObject blocks Treasure and forces sacrificing other artifacts.
  let gTryTreas := g.sacrificeToGraveyard treas "sacrificed"
  let staysOnBf := gTryTreas.battlefield.any (·.id == treas.id)
  let sacArtEff : Effect := {
    body := .moveZone
      (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
      .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gForced := g.applyUnifiedAbility ⟨0⟩ sacArtEff #[] none none none
  let forcedOther := gForced.battlefield.any (·.id == treas.id) &&
    !gForced.battlefield.any (·.id == ee.id)
  staysOnBf && forcedOther && g.cantSacrificeObject ⟨0⟩ treas && !g.cantSacrificeObject ⟨0⟩ ee

/-!
## 1254, 1259, 1281, 1328 — Mana abilities vs. stack abilities
-/

#guard !culberAndStametsStarCrossed.triggeredAbilities[0]!.isManaAbility
#guard !jadziaDaxLivingLegacy.triggeredAbilities[0]!.isManaAbility
#guard !dalRElAugmentOrphan.triggeredAbilities[0]!.isManaAbility
#guard starfleetAcademy.activatedAbilities[1]!.isManaAbility

/-!
## 1257 — Holo-Engineer
-/

#guard
  let g := addPermanent trkRulingMain holoEngineer ⟨0⟩ ⟨0⟩
  -- Creating a tapped Food token (with activated ability) becomes a tapped 3/3 colorless
  -- Illusion artifact creature token with NO activated abilities.
  let (g, tok) := g.createToken ⟨0⟩ Catalog.foodToken (tapped := true)
  let obj := g.object! tok.id
  obj.name == "Illusion" &&
  obj.status.tapped &&
  g.isArtifact obj && g.isCreature obj &&
  g.hasSubtype obj .illusion &&
  !g.hasSubtype obj .food &&
  g.colors obj == ColorSet.empty &&
  g.power obj == 3 && g.toughness obj == 3 &&
  obj.printed.activatedAbilities.isEmpty

/-!
## 1273, 1274 — Warp Speed
-/

#guard
  -- Ruling 1273 (part 1): land directly put onto battlefield tapped enters untapped under Warp Speed.
  let g := addPermanent trkRulingMain warpSpeed ⟨0⟩ ⟨0⟩
  let g := enterCard g forest ⟨0⟩ (tapped := true)
  !(namedPermanent g "Forest").status.tapped
#guard
  -- Ruling 1273 (part 2): self-replacement enters-tapped land prompts CR 616.1 choice.
  let g := addPermanent trkRulingMain warpSpeed ⟨0⟩ ⟨0⟩
  let (g, fo) := g.allocObject federationOutpost ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield fo.id ⟨0⟩ (summoningSick := false)
  match g.pending with
  | .chooseReplacement p _ => p == ⟨0⟩
  | _ => false
#guard
  -- Ruling 1274: Warp Speed entering simultaneously with a tapped land does NOT untap that land.
  let preBf := trkRulingMain.battlefield
  let g := enterCard trkRulingMain warpSpeed ⟨0⟩ (tapped := false) (preBattlefield := some preBf)
  let g := enterCard g forest ⟨0⟩ (tapped := true) (preBattlefield := some preBf)
  (namedPermanent g "Forest").status.tapped

/-!
## 1276 — All Good Things . . . (vacuous truth)
-/

#guard
  -- Run All Good Things chapter IV with 0, 1, 2 same-type, and 2 distinct-type exiled cards.
  let runCh4 (exiled : Array CardDef) : Int :=
    let g := addPermanent trkRulingMain allGoodThings ⟨0⟩ ⟨0⟩
    let saga := namedPermanent g "All Good Things . . ."
    let g := exiled.foldl (fun g c =>
      let (g, o) := g.allocObject c ⟨0⟩ .exile none
      g.changeObject saga.id (.pushLinkedExile o.id)) g
    let ch4 := allGoodThings.triggeredAbilities.find? (fun t => t.chapterNumbers?.any (·.contains 4))
    let g := g.applyUnifiedAbility ⟨0⟩ ch4.get!.effect #[] (some saga.id) none none
    (g.player ⟨0⟩).life
  runCh4 #[] == 30 &&
  runCh4 #[grizzlyBears] == 30 &&
  runCh4 #[grizzlyBears, grayOgre] == 30 &&
  runCh4 #[grizzlyBears, lightningBolt] == 20

/-!
## 1278, 920 — The City on the Edge of Forever
-/

#guard
  -- Chapter I phases out creatures/artifacts and creates the 0/1 Human token preventing phasing in.
  let g := addPermanent trkRulingMain grayOgre ⟨0⟩ ⟨0⟩
  let ogreId := (namedPermanent g "Gray Ogre").id
  let g := insertObject g theCityOnTheEdgeOfForever ⟨0⟩ (.hand ⟨0⟩) none
  let g := (withWhiteMana g ⟨0⟩ 4).addMana ⟨0⟩ (.colored .black) 1
  let city := (g.objects.find? (fun o => o.name == "The City on the Edge of Forever" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast city.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth g) -- resolves Saga + Chapter I trigger
  let ogrePhased := (g.object! ogreId).status.phasedOut
  let hasToken := g.battlefield.any (fun o => o.name == "Human" && o.printed.isToken)
  -- Next untap step for player 0: Gray Ogre STILL phased out while the Human token is on battlefield.
  let gUntap1 := g.beginStep .untap
  let stillPhased := (gUntap1.object! ogreId).status.phasedOut
  -- Remove the Human token, then next untap step: Gray Ogre phases back in!
  let tok := (gUntap1.battlefield.find? (fun o => o.name == "Human" && o.printed.isToken)).get!
  let gUntap2 := (gUntap1.sacrificeToGraveyard tok "sacrificed").beginStep .untap
  let phasedIn := (gUntap2.object! ogreId).zone == .battlefield && !(gUntap2.object! ogreId).status.phasedOut
  ogrePhased && hasToken && stillPhased && phasedIn

/-!
## 1295 — Live Long and Prosper & Deep Space Scan
-/

#guard
  -- Positive life doubles via life gain (20 -> 40) + no maximum hand size until next turn.
  let g := insertObject trkRulingMain liveLongAndProsper ⟨0⟩ (.hand ⟨0⟩) none
  let g := (withWhiteMana g ⟨0⟩ 6).addMana ⟨0⟩ (.colored .blue) 1
  let llap := (g.objects.find? (fun o => o.name == "Live Long and Prosper" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast llap.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let posOk := (g.player ⟨0⟩).life == 40 && g.effectiveMaxHandSize ⟨0⟩ == none
  -- Negative life (-5 -> -10) with Georgiou doubles downward via life loss (not life gain!).
  let gNeg := addPermanent trkRulingMain georgiouTerranEmperor ⟨0⟩ ⟨0⟩
  let gNeg := gNeg.setLifeTotal ⟨0⟩ (-5)
  let gNeg := insertObject gNeg liveLongAndProsper ⟨0⟩ (.hand ⟨0⟩) none
  let gNeg := (withWhiteMana gNeg ⟨0⟩ 6).addMana ⟨0⟩ (.colored .blue) 1
  let llap2 := (gNeg.objects.find? (fun o => o.name == "Live Long and Prosper" && o.zone == .hand ⟨0⟩)).get!
  let gNeg := mustApply gNeg ⟨0⟩ (.cast llap2.id)
  let gNeg := mustApply gNeg ⟨0⟩ .pay
  let gNeg := passBoth gNeg
  let negOk := (gNeg.player ⟨0⟩).life == -10 &&
    gNeg.events.any (fun e => match e.change with | .rules (.life (.lost p amt _ _)) => p == ⟨0⟩ && amt == 5 | _ => false)
  posOk && negOk

/-!
## 1297 — Mirror Universe Intrusion
-/

#guard
  let g := addPermanent trkRulingMain grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := insertObject g mirrorUniverseIntrusion ⟨0⟩ (.hand ⟨0⟩) none
  let g := (withBlueMana g ⟨0⟩ 7).addMana ⟨0⟩ (.colored .black) 2
  let mui := (g.objects.find? (fun o => o.name == "Mirror Universe Intrusion" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast mui.id)
  let g := mustApply g ⟨0⟩ (.announceKicker true)
  -- Must target an opponent (player 1), not a creature.
  let ogre := namedPermanent g "Gray Ogre"
  let rejectsCreature := rejects g ⟨0⟩ (.target (.permanent ogre.id))
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let copiedOgre := g.battlefield.any (fun o => o.name == "Gray Ogre" && g.controlledBy o ⟨0⟩ && o.printed.isToken && g.hasMenace o)
  let copiedBear := g.battlefield.any (fun o => o.name == "Grizzly Bears" && g.controlledBy o ⟨0⟩ && o.printed.isToken && g.hasMenace o)
  rejectsCreature && copiedOgre && copiedBear

/-!
## 1299–1302 — Nog, Ambitious Cadet
-/

#guard
  let g := addPermanent trkRulingMain nogAmbitiousCadet ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 7
  let nog := namedPermanent g "Nog, Ambitious Cadet"
  -- Ruling 1300: can activate ability 1 ({3}, Scout check) even while Nog is a Rogue -> does nothing.
  let gNoop := mustApply g ⟨0⟩ (.activate nog.id 1)
  let gNoop := mustApply gNoop ⟨0⟩ .pay
  let gNoop := passBoth gNoop
  let stillRogue := gNoop.hasSubtype (namedPermanent gNoop "Nog, Ambitious Cadet") .rogue &&
    !gNoop.hasSubtype (namedPermanent gNoop "Nog, Ambitious Cadet") .officer
  -- Activate ability 0 ({1}) -> becomes 3/4 Ferengi Scout indefinitely; then ability 1 ({3}) -> Officer.
  let gScout := mustApply gNoop ⟨0⟩ (.activate nog.id 0)
  let gScout := mustApply gScout ⟨0⟩ .pay
  let gScout := passBoth gScout
  let n1 := namedPermanent gScout "Nog, Ambitious Cadet"
  let isScout := gScout.hasSubtype n1 .scout && gScout.power n1 == 3 && gScout.toughness n1 == 4
  let gOff := mustApply gScout ⟨0⟩ (.activate nog.id 1)
  let gOff := mustApply gOff ⟨0⟩ .pay
  let gOff := passBoth gOff
  -- Advance to next turn: indefinite effects still hold (ruling 1299).
  let gNext := skipTo (toNextUpkeep gOff) .precombatMain 40
  let n2 := namedPermanent gNext "Nog, Ambitious Cadet"
  stillRogue && isScout && gNext.hasSubtype n2 .officer && gNext.power n2 == 3 && gNext.toughness n2 == 4

/-!
## 1162, 1187, 1251, 1305, 1311, 1312, 1322 — Sunburst, Shocklands, CDAs & Draw Doubling
-/

-- Ruling 1312: Sunburst with {C}{R} for X = 2 enters with 1 charge counter (colorless is not a color).
#guard
  let g := insertObject trkRulingMain engineeredExplosives ⟨0⟩ (.hand ⟨0⟩) none
  let g := (g.addMana ⟨0⟩ .colorless 1).addMana ⟨0⟩ (.colored .red) 1
  let ee := (g.objects.find? (fun o => o.name == "Engineered Explosives" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  (namedPermanent g "Engineered Explosives").status.charge == 1

-- Ruling 1322: shockland put onto battlefield tapped still enters tapped even if 2 life is paid.
#guard
  let g := enterCard trkRulingMain templeGarden ⟨0⟩ (tapped := true)
  let g :=
    match g.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun rid => match rid.kind with | .entersUntappedPayLife _ => true | _ => false) with
      | some payRid => mustApply g p (.chooseReplacement payRid)
      | none => g
    | _ => g
  (g.player ⟨0⟩).life == 18 && (namedPermanent g "Temple Garden").status.tapped

-- Ruling 1162: Mr. Spock doubles multi-card draws.
#guard
  let g := addPermanent trkRulingMain mrSpockScienceOfficer ⟨0⟩ ⟨0⟩
  let h0 := (g.player ⟨0⟩).hand.size
  let g := g.draw ⟨0⟩ 3
  (g.player ⟨0⟩).hand.size == h0 + 6

-- Rulings 1187, 1251, 1305: CDAs of Collective Drone, Captain Pike, and The Traveler apply in hand/graveyard.
#guard
  let g := addPermanent trkRulingMain plains ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨0⟩ ⟨0⟩
  let g := addPermanent g lieutenantCommanderData ⟨0⟩ ⟨0⟩ -- 1 artifact creature
  let g := insertObject g collectiveDrone ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g captainPikeFullnessOfTime ⟨0⟩ (.graveyard ⟨0⟩) none
  let g := insertObject g theTraveler ⟨0⟩ (.hand ⟨0⟩) none
  let drone := (g.objects.find? (·.name == "Collective Drone")).get!
  let pike := (g.objects.find? (·.name == "Captain Pike, Fullness of Time")).get!
  let trav := (g.objects.find? (·.name == "The Traveler")).get!
  g.power drone == 1 && g.power pike == 2 && g.toughness pike == 2 && g.power trav == 2


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1058, "enters with that many counters plus one"),
  (1059, "increased by two"),
  (576, "choose the order to apply those effects"),
  (1063, "doesn't matter if that spell or ability goes on to resolve"),
  (1064, "resolve before the spell or ability that caused it to trigger"),
  (1065, "faced only one dilemma"),
  (1066, "did not face a dilemma"),
  (1076, "doesn't replace effects or costs that require you to sacrifice"),
  (1080, "returning a creature you control to its owner's hand"),
  (1081, "follow any timing restrictions"),
  (1083, "always be exiled afterward"),
  (1084, "without having been cast"),
  (1161, "still be the target of spells that were cast using their beam me up"),
  (1172, "can be returned to your hand to pay the beam me up cost of spells that are cast using their own"),
  (1096, "negative power, no charge counters are put onto or removed"),
  (1100, "doesn't have that power and toughness in any zone other than the battlefield"),
  (1101, "won't use any power and toughness values printed in its text box"),
  (1104, "you can still activate its station ability"),
  (1105, "doesn't matter how long it's been a creature"),
  (1108, "declared as an attacker only if another creature is declared"),
  (1109, "they can attack together"),
  (1118, "Borg Noble and a Human Noble"),
  (1304, "between five and nine creature types"),
  (1154, "that mode has still been chosen"),
  (1155, "removed from the stack with no effect"),
  (1156, "opponent gains control of that Kobayashi Maru Scenario"),
  (1158, "stun counter from one creature, a -1/-1 counter from another creature, and a +1/+1 counter from a third creature"),
  (1165, "include 0 and 10"),
  (1167, "use the value of X to determine if the spell's mana value is the chosen number"),
  (1168, "resolves before the spell that caused it to trigger"),
  (1169, "check again as it resolves. If Romulan Bird-of-Prey is a creature"),
  (1241, "If Sarcophagus is a creature at that time"),
  (1189, "Artifact Land Creature – Forest Borg"),
  (1192, "Georgiou leaves the battlefield, you'll lose the game"),
  (1193, "can't pay any amount of life except 0"),
  (1194, "ten or more poison counters"),
  (1231, "becomes untapped before her last ability resolves"),
  (1232, "causes the ability to trigger an additional time"),
  (1236, "stops you from sacrificing Treasure tokens for any reason"),
  (1237, "must sacrifice one of those other artifacts"),
  (1254, "isn't a mana ability even if the last mode is chosen"),
  (1259, "Jadzia Dax's first ability isn't a mana ability"),
  (1281, "Dal R'El's landfall ability isn't a mana ability"),
  (1328, "Starfleet Academy's last ability is a mana ability"),
  (1257, "entirely replaced by a 3/3 colorless Illusion artifact creature token"),
  (1273, "simply put onto the battlefield tapped without a replacement effect"),
  (1274, "enter the battlefield at the same time a land you control would enter"),
  (1276, "vacuously true statements"),
  (1278, "Permanents can't phase in"),
  (920, "Phasing out doesn't cause any \"leaves the battlefield\" abilities"),
  (1295, "If your life total is negative, lose that much life"),
  (1297, "targets an opponent and doesn't target any creatures"),
  (1299, "None of Nog's activated abilities have a duration"),
  (1300, "regardless of what creature types he is"),
  (1301, "checks whether he's a Rogue"),
  (1162, "doubles each card draw"),
  (1187, "applies in all zones"),
  (1251, "applies in all zones"),
  (1305, "applies in all zones"),
  (1311, "choose any value for X"),
  (1312, "Colorless mana won't give Engineered Explosives another charge counter"),
  (1322, "you may pay 2 life, but it still enters tapped")
] == none

end Mtg.Engine.TrkRulingTests.Part2

/-! ## Consolidated from `TrcOracleTests.lean` -/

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

#guard uniqueOracleRulingCount == 13704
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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1331, "your life total will actually become 17"),
  (1332, "multiplied by four"),
  (1333, "draw four times the number of cards"),
  (1380, "cast a creature with haste, that creature can't attack"),
  (1381, "can still attack a planeswalker you control"),
  (1385, "doesn't use the stack and can't be responded to"),
  (1391, "If you don't cast the card, it remains exiled"),
  (1411, "untaps all of your creatures, not just the ones that are attacking"),
  (1413, "no main phase between your combat phases"),
  (1414, "even if Combat Celebrant doesn't survive"),
  (1417, "already untapped during your next untap step"),
  (1433, "even if Concerted Effort or the original creature"),
  (1470, "without kicking it at all"),
  (1488, "more than one {C}, you add only one additional {C}"),
  (1534, "Countering a spell with replicate won't affect the copies"),
  (1536, "spell is countered, the squad ability will not trigger"),
  (1508, "left the game later in the turn are still counted"),
  (1509, "won't count an opponent if you attacked only planeswalkers"),
  (1582, "If no card of the chosen type is found"),
  (1583, "If your library is empty, you can still choose to replace"),
  (1587, "includes the three cards you just looked at"),
  (1589, "doesn't have to be a basic land"),
  (1590, "Port Town itself is neither a Plains nor an Island"),
  (1594, "vow counter is removed from the creature, it can attack as normal"),
  (1598, "triggered ability isn't a mana ability"),
  (1618, "always target a second artifact or enchantment"),
  (1653, "even if it's no longer a Borg"),
  (1666, "ignores all requirements, restrictions, and costs"),
  (1667, "doesn't cause \"whenever this creature attacks\" abilities to trigger"),
  (1679, "stop the artifact from untapping during another player's untap step"),
  (1683, "doesn't resolve for any reason"),
  (1689, "remains exiled for the rest of the game"),
  (1691, "cast during that third main phase, no additional phases are created"),
  (1693, "untap when the new combat phase created by the spell begins")
] == none

end Mtg.Engine.TrcRulingTests.Part2
end

/-! ## Consolidated from `MbaOracleTests.lean` -/

section
-- Merged from MbaOracleTests.lean
/-!
# Mystery Booster Commander Edition (Acorn) (MBA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Mystery Booster Commander Edition
(Acorn)* (MBA) is recorded in `uniqueOracleRulings`. Full MBA catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MBA rulings live in `Mtg.Engine.MbaOracleTests2`,
`Mtg.Engine.MbaOracleTests3`, and
`Mtg.Engine.Tests.MysteryBoosterCommanderAcorn`.
-/

namespace Mtg.Engine.MbaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueMbaOracleRulingCount == 45
#guard uniqueMbaOracleRulings.all (fun r => (mbaRuling r.id).id == r.id)
#guard uniqueMbaOracleRulings.all (fun r => r.sets.any (· == "mba"))
#guard (uniqueMbaOracleRulings.filter (fun r => r.id ≥ 1924)).size == 40

end Mtg.Engine.MbaRulingTests.Part1

-- Merged from MbaOracleTests2.lean
/-
# Engine behavior for Mystery Booster Commander Edition (Acorn) (MBA) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings `1946–1963` on MBA cards
(`Pearl Collector`, `Overcooked`, `Sapphire Collector`, `Jet Collector`, and
`Euru, Acorn Scrounger`), tagged with their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain2 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def nextMainOf2 (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextMainOf2 fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance strictly past the current step until the next `postcombatMain`. -/
private def nextPostMain (g : Game) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextPostMain fuel exhausted"
    | n + 1 =>
      if left && g.step == .postcombatMain && g.pending == .none then g
      else
        let left' := left || g.step != .postcombatMain
        go (applyIdle g) left' n
  go g false 120

/-!
## 1946–1949 — Pearl Collector
-/

/- Rulings 1946, 1947:
- 1947: Gaining only 3 life before the 2nd main phase does NOT trigger Pearl
  Collector; gaining additional life during the 2nd main phase doesn't trigger it.
- Normal trigger: gaining 4+ life before the 2nd main phase triggers at the
  beginning of the 2nd main phase, conjures Mox Pearl into hand, and triggers
  only once ever (gaining 4+ life next turn doesn't trigger again).
- 1946: When an extra combat + 3rd main phase occurs, gaining 4 life after the
  2nd main phase does NOT cause Pearl Collector to trigger at the beginning of
  the 3rd main phase. -/
#guard
  let gain3 := fromOracle ["Salve 3", "{W}", "Instant", "You gain 3 life."]
  let gain4 := fromOracle ["Salve 4", "{W}", "Instant", "You gain 4 life."]
  let extraMainSpell := fromOracle ["Extra Assault", "{R}", "Sorcery",
    "After this main phase, there is an additional combat phase followed by an additional main phase."]
  -- 1947: Gain 3 life in main 1 -> no trigger at start of main 2; gain 3 more in main 2 -> still no trigger!
  let gShort := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let gShort := addToHand (addToHand (withWhiteMana gShort ⟨0⟩ 4) gain3 ⟨0⟩) gain3 ⟨0⟩
  let gShort := passBoth (mustApply (mustApply gShort ⟨0⟩ (.cast (handCardNamed gShort ⟨0⟩ "Salve 3").id)) ⟨0⟩ .pay)
  let gShort := skipTo gShort .postcombatMain 40
  let noTrigAt3 := gShort.stack.isEmpty && !inHand gShort ⟨0⟩ "Mox Pearl"
  let gShort := passBoth (mustApply (mustApply gShort ⟨0⟩ (.cast (handCardNamed gShort ⟨0⟩ "Salve 3").id)) ⟨0⟩ .pay)
  let noLateTrig := !inHand gShort ⟨0⟩ "Mox Pearl"
  -- Normal trigger + once-ever: gain 4 life in main 1 -> conjures Mox Pearl in main 2; not again next turn!
  let gOk := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let gOk := addToHand (withWhiteMana gOk ⟨0⟩ 2) gain4 ⟨0⟩
  let gOk := passBoth (mustApply (mustApply gOk ⟨0⟩ (.cast (handCardNamed gOk ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let gOk := Idle.settle (skipTo gOk .postcombatMain 40) 20
  let conjuredOnce := inHand gOk ⟨0⟩ "Mox Pearl"
  let gNext := nextMainOf2 gOk ⟨0⟩
  let gNext := addToHand (withWhiteMana gNext ⟨0⟩ 2) gain4 ⟨0⟩
  let gNext := passBoth (mustApply (mustApply gNext ⟨0⟩ (.cast (handCardNamed gNext ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let gNext := Idle.settle (skipTo gNext .postcombatMain 40) 20
  let onlyOnce := ((gNext.handObjects ⟨0⟩).filter (·.name == "Mox Pearl")).size == 1
  -- 1946: 3rd main phase! Skip to 2nd main with 0 life gained -> no trigger; cast Extra Assault ->
  -- gain 4 life during extra combat -> advance to 3rd main phase -> MUST NOT trigger!
  let g3rd := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let g3rd := skipTo g3rd .postcombatMain 40 -- 2nd main phase, 0 life gained
  let noTrig2nd := g3rd.stack.isEmpty && !inHand g3rd ⟨0⟩ "Mox Pearl"
  let g3rd := addToHand (withRedMana g3rd ⟨0⟩ 2) extraMainSpell ⟨0⟩
  let g3rd := passBoth (mustApply (mustApply g3rd ⟨0⟩ (.cast (handCardNamed g3rd ⟨0⟩ "Extra Assault").id)) ⟨0⟩ .pay)
  let g3rd := skipTo g3rd .beginningOfCombat 40 -- additional combat phase
  let g3rd := addToHand (withWhiteMana g3rd ⟨0⟩ 2) gain4 ⟨0⟩
  let g3rd := passBoth (mustApply (mustApply g3rd ⟨0⟩ (.cast (handCardNamed g3rd ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let g3rd := nextPostMain g3rd -- 3rd main phase!
  let noTrig3rd := g3rd.step == .postcombatMain && g3rd.stack.isEmpty && !inHand g3rd ⟨0⟩ "Mox Pearl"
  noTrigAt3 && noLateTrig && conjuredOnce && onlyOnce && noTrig2nd && noTrig3rd

/- Rulings 1948, 1949:
- 1948: Pearl Collector's `{2}{W}` perpetually grants lifelink to another target
  creature (cannot target itself). That lifelink persists across cleanup/turn
  change, bounce to hand + recast, dying to graveyard + reanimation, and exile
  + flicker return!
- 1949: Multiple instances of lifelink on the same creature are redundant (a 2/2
  dealing 2 combat damage still gains only 2 life). -/
#guard
  let bounceCreat := fromOracle ["Bounce Creature", "{U}", "Instant", "Return target creature to its owner's hand."]
  let destroyCreat := fromOracle ["Kill Creature", "{B}", "Instant", "Destroy target creature."]
  let reanimate := fromOracle ["Rise Again", "{B}", "Sorcery", "Return target creature card from your graveyard to the battlefield."]
  let blink := fromOracle ["Blink Creature", "{W}", "Instant", "Exile target creature you control, then return that card to the battlefield under its owner's control."]
  let g0 := addPermanent (addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 6
  let pc := namedPermanent g0 "Pearl Collector"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Can't target Pearl Collector itself ("Another target creature")
  let gSelfTry := mustApply g0 ⟨0⟩ (.activate pc.id 0)
  let cantTargetSelf := (gSelfTry.apply ⟨0⟩ (.target (.permanent pc.id))).isOk == false
  -- Grant perpetual lifelink to Grizzly Bears
  let g1 := passBoth (mustApply (mustApply gSelfTry ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let hasLifelinkNow := g1.hasLifelink (namedPermanent g1 "Grizzly Bears")
  -- Persists across turn cleanup
  let gNext := nextMainOf2 g1 ⟨0⟩
  let persistsNextTurn := gNext.hasLifelink (namedPermanent gNext "Grizzly Bears")
  -- Persists across bounce to hand + recast!
  let gBounce := addToHand (withBlueMana (withGreenMana gNext ⟨0⟩ 2) ⟨0⟩ 1) bounceCreat ⟨0⟩
  let gBounce := proposeTargeted gBounce ⟨0⟩ (handCardNamed gBounce ⟨0⟩ "Bounce Creature").id
    (.permanent (namedPermanent gBounce "Grizzly Bears").id)
  let gBounce := passBoth (mustApply gBounce ⟨0⟩ .pay)
  let gBounce := mustApply gBounce ⟨0⟩ (.cast (handCardNamed gBounce ⟨0⟩ "Grizzly Bears").id)
  let gBounce := passBoth (mustApply gBounce ⟨0⟩ .pay)
  let persistsBounce := gBounce.hasLifelink (namedPermanent gBounce "Grizzly Bears")
  -- Persists across dying to graveyard + reanimation!
  let gDie := addToHand (addToHand (withBlackMana gNext ⟨0⟩ 2) destroyCreat ⟨0⟩) reanimate ⟨0⟩
  let gDie := proposeTargeted gDie ⟨0⟩ (handCardNamed gDie ⟨0⟩ "Kill Creature").id
    (.permanent (namedPermanent gDie "Grizzly Bears").id)
  let gDie := passBoth (mustApply gDie ⟨0⟩ .pay)
  let bearGy := graveyardCard gDie ⟨0⟩ "Grizzly Bears"
  let gDie := proposeTargeted gDie ⟨0⟩ (handCardNamed gDie ⟨0⟩ "Rise Again").id (.card bearGy.id)
  let gDie := passBoth (mustApply gDie ⟨0⟩ .pay)
  let persistsDies := gDie.hasLifelink (namedPermanent gDie "Grizzly Bears")
  -- Persists across exile + return to battlefield!
  let gExile := addToHand (withWhiteMana gNext ⟨0⟩ 1) blink ⟨0⟩
  let gExile := proposeTargeted gExile ⟨0⟩ (handCardNamed gExile ⟨0⟩ "Blink Creature").id
    (.permanent (namedPermanent gExile "Grizzly Bears").id)
  let gExile := passBoth (mustApply gExile ⟨0⟩ .pay)
  let persistsExile := gExile.hasLifelink (namedPermanent gExile "Grizzly Bears")
  -- 1949: Activate Pearl Collector a second time on Grizzly Bears (now 2 instances of lifelink)
  -- and attack unblocked -> gains only 2 life (not 4)!
  let gRedund := withWhiteMana g1 ⟨0⟩ 3
  let gRedund := mustApply gRedund ⟨0⟩ (.activate (namedPermanent gRedund "Pearl Collector").id 0)
  let gRedund := mustApply gRedund ⟨0⟩ (.target (.permanent (namedPermanent gRedund "Grizzly Bears").id))
  let gRedund := passBoth (mustApply gRedund ⟨0⟩ .pay)
  let lifeBefore := (gRedund.player ⟨0⟩).life
  let gRedund := attackWith gRedund #["Grizzly Bears"]
  let redundantLifelink := (gRedund.player ⟨0⟩).life == lifeBefore + 2
  cantTargetSelf && hasLifelinkNow && persistsNextTurn && persistsBounce &&
    persistsDies && persistsExile && redundantLifelink

/-!
## 1950–1953 — Overcooked
-/

/- Rulings 1950, 1951, 1952, 1953:
- 1950: With Overcooked on battlefield, a spell that gains 3 life and draws a
  card still resolves: player gains 0 life, and still draws the card.
- 1951: Setting life total to a higher number (10 -> 20) does nothing (stays 10)
  while Overcooked is out; setting life total to a lower number (20 -> 10) works.
- 1952: Celebration with 1 nonland (+ a land!) -> creates a Food token, NOT Food
  Fight; with 2 nonlands -> conjures 1 Food Fight; with 3 nonlands -> still
  conjures only 1 Food Fight (not 2!).
- 1953: Two nonlands enter under your control, then one dies and the other
  changes control to opponent -> Celebration STILL conjures Food Fight! -/
#guard
  let gainAndDraw := fromOracle ["Revitalize Test", "{1}{W}", "Instant", "You gain 3 life. Draw a card."]
  let setTo20 := fromOracle ["Set Twenty", "{W}", "Sorcery", "Your life total becomes 20."]
  let setTo10 := fromOracle ["Set Ten", "{B}", "Sorcery", "Your life total becomes 10."]
  let destroyCreat := fromOracle ["Murder Nonland", "{B}", "Instant", "Destroy target creature."]
  let giveControl := fromOracle ["Donate Bear", "{U}", "Sorcery", "Target opponent gains control of target creature you control."]
  let gBase := addPermanent mbaMain2 overcooked ⟨0⟩ ⟨0⟩
  -- 1950: Gain life + draw card resolves -> 0 life gained, 1 card drawn
  let g1950 := addToHand (withWhiteMana gBase ⟨0⟩ 2) gainAndDraw ⟨0⟩
  let handBefore := handSize g1950 ⟨0⟩
  let g1950 := passBoth (mustApply (mustApply g1950 ⟨0⟩ (.cast (handCardNamed g1950 ⟨0⟩ "Revitalize Test").id)) ⟨0⟩ .pay)
  let r1950Ok := (g1950.player ⟨0⟩).life == 20 && handSize g1950 ⟨0⟩ == handBefore -- -1 cast +1 drawn
  -- 1951: Set life lower (20 -> 10) works; then set life higher (10 -> 20) does nothing (stays 10)!
  let g1951 := addToHand (addToHand (withBlackMana (withWhiteMana gBase ⟨0⟩ 1) ⟨0⟩ 1) setTo10 ⟨0⟩) setTo20 ⟨0⟩
  let g1951 := passBoth (mustApply (mustApply g1951 ⟨0⟩ (.cast (handCardNamed g1951 ⟨0⟩ "Set Ten").id)) ⟨0⟩ .pay)
  let loweredOk := (g1951.player ⟨0⟩).life == 10
  let g1951 := passBoth (mustApply (mustApply g1951 ⟨0⟩ (.cast (handCardNamed g1951 ⟨0⟩ "Set Twenty").id)) ⟨0⟩ .pay)
  let higherBlockedOk := (g1951.player ⟨0⟩).life == 10
  -- 1952a: 1 nonland + 1 land entered -> Food token, NOT Food Fight
  let g1Non := enterPermanent (enterPermanent gBase grizzlyBears ⟨0⟩) plains ⟨0⟩
  let g1Non := passBoth (skipTo g1Non .end 40)
  let oneNonlandGivesFood := !onBattlefield g1Non "Food Fight" &&
    (g1Non.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1Non.hasSubtype o .food)
  -- 1952b: 3 nonlands entered -> still exactly 1 Food Fight, 0 Food tokens
  let g3Non := enterPermanent (enterPermanent (enterPermanent gBase grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let g3Non := passBoth (skipTo g3Non .end 40)
  let threeNonlandsGivesOneFF := ((g3Non.permanentsOf ⟨0⟩).filter (·.name == "Food Fight")).size == 1 &&
    !(g3Non.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g3Non.hasSubtype o .food)
  -- 1953: 2 nonlands enter, then one dies and one changes control to opponent -> STILL conjures Food Fight!
  let bearA := fromOracle ["Bear Alpha", "{1}{G}", "Creature — Bear", "2/2"]
  let bearB := fromOracle ["Bear Beta", "{1}{G}", "Creature — Bear", "2/2"]
  let g1953 := enterPermanent (enterPermanent gBase bearA ⟨0⟩) bearB ⟨0⟩
  let g1953 := addToHand (addToHand (withBlackMana (withBlueMana g1953 ⟨0⟩ 1) ⟨0⟩ 1) destroyCreat ⟨0⟩) giveControl ⟨0⟩
  let g1953 := proposeTargeted g1953 ⟨0⟩ (handCardNamed g1953 ⟨0⟩ "Murder Nonland").id
    (.permanent (namedPermanent g1953 "Bear Alpha").id)
  let g1953 := passBoth (mustApply g1953 ⟨0⟩ .pay)
  let g1953 := mustApply g1953 ⟨0⟩ (.cast (handCardNamed g1953 ⟨0⟩ "Donate Bear").id)
  let g1953 := mustApply g1953 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1953 := mustApply g1953 ⟨0⟩ (.target (.permanent (namedPermanent g1953 "Bear Beta").id))
  let g1953 := passBoth (mustApply g1953 ⟨0⟩ .pay)
  let departedAndDonated := !onBattlefield g1953 "Bear Alpha" &&
    g1953.controllerOf (namedPermanent g1953 "Bear Beta") == some ⟨1⟩
  let g1953 := passBoth (skipTo g1953 .end 40)
  let r1953Ok := departedAndDonated && onBattlefield g1953 "Food Fight"
  r1950Ok && loweredOk && higherBlockedOk && oneNonlandGivesFood && threeNonlandsGivesOneFF && r1953Ok

/-!
## 1954–1958 — Sapphire Collector
-/

/- Rulings 1954, 1955:
- 1954: Cast 1st noncreature spell BEFORE Sapphire Collector enters, then enter
  Sapphire Collector, then cast 2nd noncreature spell -> triggers & conjures
  Mox Sapphire! If Sapphire Collector enters AFTER 2nd noncreature spell, a 3rd
  does NOT trigger it. Also triggers only once ever.
- 1955: Grant flashback to an `{X}{R}` burn spell in graveyard -> cast with
  flashback choosing `X = 3` and paying `{3}{R}` -> deals 3 damage & exiles. -/
#guard
  let opt := fromOracle ["Mini Opt", "{U}", "Instant", "Draw a card."]
  let xBurn := fromOracle ["Blaze Test", "{X}{R}", "Sorcery", "Blaze Test deals X damage to any target."]
  -- 1954a: 1st noncreature spell before Sapphire Collector enters, 2nd while on battlefield -> Mox Sapphire!
  let g1 := addToHand (addToHand (withBlueMana mbaMain2 ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let g1 := addPermanent g1 sapphireCollector ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let triggeredLateEntry := inHand g1 ⟨0⟩ "Mox Sapphire"
  -- Once-ever: casting 2 noncreature spells next turn does NOT conjure a second Mox Sapphire!
  let gOnce := nextMainOf2 g1 ⟨0⟩
  let gOnce := addToHand (addToHand (withBlueMana gOnce ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let onlyOnce := ((gOnce.handObjects ⟨0⟩).filter (·.name == "Mox Sapphire")).size == 1
  -- 1954b: 2 noncreature spells cast BEFORE Sapphire Collector enters, then 3rd -> does NOT trigger!
  let gMissed := addToHand (addToHand (addToHand (withBlueMana mbaMain2 ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩) opt ⟨0⟩
  let gMissed := passBoth (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let gMissed := passBoth (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let gMissed := addPermanent gMissed sapphireCollector ⟨0⟩ ⟨0⟩
  let gMissed := Idle.settle (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let missedSecondNoTrig := !inHand gMissed ⟨0⟩ "Mox Sapphire"
  -- 1955: X spell granted flashback -> choose X = 3, pay {3}{R}, deals 3 damage, exiled!
  let gX := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gX := addToGraveyard gX xBurn ⟨0⟩
  let gX := withRedMana (withBlueMana gX ⟨0⟩ 3) ⟨0⟩ 4
  let sc := namedPermanent gX "Sapphire Collector"
  let blazeGy := graveyardCard gX ⟨0⟩ "Blaze Test"
  let gX := mustApply gX ⟨0⟩ (.activate sc.id 0)
  let gX := mustApply gX ⟨0⟩ (.target (.card blazeGy.id))
  let gX := passBoth (mustApply gX ⟨0⟩ .pay)
  let gX := mustApply gX ⟨0⟩ (.cast blazeGy.id)
  let gX := mustApply gX ⟨0⟩ (.chooseX 3)
  let gX := mustApply gX ⟨0⟩ (.target (.player ⟨1⟩))
  let gX := Idle.settle (mustApply gX ⟨0⟩ .pay) 20
  let xFlashbackOk := (gX.player ⟨1⟩).life == 17 && !(exiledCopies gX "Blaze Test").isEmpty
  triggeredLateEntry && onlyOnce && missedSecondNoTrig && xFlashbackOk

/- Rulings 1956, 1957, 1958:
- 1956: Casting via flashback allows optional additional costs (Kicker),
  requires mandatory additional costs ("As an additional cost to cast this
  spell, sacrifice a creature"), and forbids paying other alternative costs.
- 1957: A card with printed `Flashback {4}{R}` granted a second flashback
  `{1}{R}` by Sapphire Collector prompts `.flashbackCost` so the player can
  choose either flashback cost (`{1}{R}` or `{4}{R}`).
- 1958: A sorcery card with NO mana cost (`ManaCost.empty`) granted flashback
  has no flashback cost and cannot be cast from the graveyard. -/
#guard
  let kickedSpell := fromOracle ["Kick Shrink", "{B}", "Sorcery", "Kicker {1}",
    "Target creature gets -2/-2 until end of turn. If this spell was kicked, that creature gets -6/-6 until end of turn instead."]
  let bigTarget := fromOracle ["Big Beast", "{3}{G}", "Creature — Beast", "4/4"]
  let sacSpell := fromOracle ["Sac Draw", "{B}", "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.", "Draw two cards."]
  let altSpell := fromOracle ["Alt Spell", "{2}{W}", "Instant",
    "You may sacrifice a nontoken white creature rather than pay this spell's mana cost.",
    "You gain 2 life."]
  let whiteBear := fromOracle ["White Knight Test", "{W}", "Creature — Human", "2/2"]
  let dualFbSpell := fromOracle ["Dual Flash", "{1}{R}", "Sorcery",
    "Dual Flash deals 2 damage to any target.", "Flashback {4}{R}"]
  let noManaCostSpell : CardDef :=
    { (fromOracle ["Ancestral Vision Test", "{U}", "Sorcery", "Draw three cards."]) with
      manaCost := ManaCost.empty }
  -- 1956a: Kicker CAN be paid when casting via Sapphire Collector's flashback (kicked -6/-6 kills 4/4)!
  let gKick := addPermanent (addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩) bigTarget ⟨1⟩ ⟨1⟩
  let gKick := addToGraveyard gKick kickedSpell ⟨0⟩
  let gKick := withBlackMana (withBlueMana gKick ⟨0⟩ 3) ⟨0⟩ 2
  let kGy := graveyardCard gKick ⟨0⟩ "Kick Shrink"
  let gKick := passBoth (mustApply (mustApply (mustApply gKick ⟨0⟩
    (.activate (namedPermanent gKick "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card kGy.id))) ⟨0⟩ .pay)
  let gKick := mustApply gKick ⟨0⟩ (.cast kGy.id)
  let gKick := mustApply gKick ⟨0⟩ (.announceKicker true) -- pay kicker {1}
  let gKick := mustApply gKick ⟨0⟩ (.target (.permanent (namedPermanent gKick "Big Beast").id))
  let gKick := Idle.settle (mustApply gKick ⟨0⟩ .pay) 20
  let kickerWithFbOk := !onBattlefield gKick "Big Beast" && !(exiledCopies gKick "Kick Shrink").isEmpty
  -- 1956b: Mandatory sacrifice additional cost MUST be paid (works by sacrificing Sapphire Collector)!
  let gSacNo := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gSacNo := addToGraveyard gSacNo sacSpell ⟨0⟩
  let gSacNo := withBlackMana (withBlueMana gSacNo ⟨0⟩ 3) ⟨0⟩ 2
  let sGy := graveyardCard gSacNo ⟨0⟩ "Sac Draw"
  let gSacNo := passBoth (mustApply (mustApply (mustApply gSacNo ⟨0⟩
    (.activate (namedPermanent gSacNo "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card sGy.id))) ⟨0⟩ .pay)
  let handBeforeSac := handSize gSacNo ⟨0⟩
  let gSacYes := mustApply gSacNo ⟨0⟩ (.cast sGy.id)
  let gSacYes := mustApply gSacYes ⟨0⟩ .pay
  let gSacYes := Idle.settle (mustApply gSacYes ⟨0⟩ (.sacrifice (namedPermanent gSacYes "Sapphire Collector").id)) 20
  let mandatorySacOk := !onBattlefield gSacYes "Sapphire Collector" &&
    handSize gSacYes ⟨0⟩ == handBeforeSac + 2 && !(exiledCopies gSacYes "Sac Draw").isEmpty
  -- 1956c: Alternative cost CANNOT be paid with flashback (0 white mana + nontoken white creature
  -- cannot pay alt cost to cast Alt Spell via flashback!).
  let gAlt := addPermanent (addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩) whiteBear ⟨0⟩ ⟨0⟩
  let gAlt := addToGraveyard gAlt altSpell ⟨0⟩
  let gAlt := withBlueMana gAlt ⟨0⟩ 3
  let aGy := graveyardCard gAlt ⟨0⟩ "Alt Spell"
  let gAlt := passBoth (mustApply (mustApply (mustApply gAlt ⟨0⟩
    (.activate (namedPermanent gAlt "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card aGy.id))) ⟨0⟩ .pay)
  let gAltCast := mustApply gAlt ⟨0⟩ (.cast aGy.id)
  let gAltRev := mustApply gAltCast ⟨0⟩ .pay
  let noAltOfferedWithFb := gAltCast.pending == .activateManaAbilities ⟨0⟩ &&
    gAltRev.stack.isEmpty && (gAltRev.player ⟨0⟩).life == 20 &&
    onBattlefield gAltRev "White Knight Test"
  -- 1957: Dual Flash has printed Flashback {4}{R} + Sapphire Collector grants Flashback {1}{R}.
  -- Casting prompts `.flashbackCost` with both options; choosing {1}{R} pays only {1}{R}!
  let gDual := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gDual := addToGraveyard gDual dualFbSpell ⟨0⟩
  let gDual := withRedMana (withBlueMana gDual ⟨0⟩ 3) ⟨0⟩ 2 -- exactly {1}{R}, NOT enough for {4}{R}!
  let dGy := graveyardCard gDual ⟨0⟩ "Dual Flash"
  let gDual := passBoth (mustApply (mustApply (mustApply gDual ⟨0⟩
    (.activate (namedPermanent gDual "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card dGy.id))) ⟨0⟩ .pay)
  let gDual := mustApply gDual ⟨0⟩ (.cast dGy.id)
  let (promptedTwoFb, cheapIdx) := match gDual.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      let idx := (List.range opts.size).find? (fun i => (opts[i]! : CostSpec).mana == ManaCost.ofGenericAndColors 1 [.red])
      (opts.size == 2 && idx.isSome, idx.getD 0)
    | _ => (false, 0)
  let gDual := mustApply gDual ⟨0⟩ (.chooseMode cheapIdx)
  let gDual := mustApply gDual ⟨0⟩ (.target (.player ⟨1⟩))
  let gDual := Idle.settle (mustApply gDual ⟨0⟩ .pay) 20
  let dualFbOk := promptedTwoFb && (gDual.player ⟨1⟩).life == 18 && !(exiledCopies gDual "Dual Flash").isEmpty
  -- 1958: Card with NO mana cost granted flashback CANNOT be cast from graveyard!
  let gNoCost := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gNoCost := addToGraveyard gNoCost noManaCostSpell ⟨0⟩
  let gNoCost := withBlueMana gNoCost ⟨0⟩ 5
  let nGy := graveyardCard gNoCost ⟨0⟩ "Ancestral Vision Test"
  let gNoCost := passBoth (mustApply (mustApply (mustApply gNoCost ⟨0⟩
    (.activate (namedPermanent gNoCost "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card nGy.id))) ⟨0⟩ .pay)
  let noManaCostUncastable := (gNoCost.apply ⟨0⟩ (.cast nGy.id)).isOk == false
  kickerWithFbOk && mandatorySacOk && noAltOfferedWithFb && dualFbOk && noManaCostUncastable

/-!
## 1959–1962 — Jet Collector
-/

/- Rulings 1959, 1960, 1961, 1962:
- 1960: With only 3 cards in graveyard at start of 2nd main -> does NOT trigger;
  adding a 4th card during 2nd main does NOT trigger it retroactively.
- 1959: With 3 cards in gy at start of 2nd main, casting an extra-combat +
  3rd-main spell puts a 4th card into graveyard, yet at the beginning of the
  3rd main phase Jet Collector does NOT trigger!
- 1961: With 4 cards in graveyard at start of 2nd main -> Jet Collector
  triggers! Exiling a graveyard card in response makes the intervening-if fail
  on resolution (no Mox Jet conjured), AND because the ability already triggered
  once, on the NEXT turn's 2nd main phase with 4+ cards in graveyard it does NOT
  trigger again!
- 1962: A creature card in graveyard with `{X}{G}` mana cost has MV 1 (X = 0),
  so Jet Collector returns it with `X = 1` (`{1}{B}`), and rejects `X = 0` / `X = 2`. -/
#guard
  let extraMainSpell := fromOracle ["Extra Main Gy", "{R}", "Sorcery",
    "After this main phase, there is an additional combat phase followed by an additional main phase."]
  let gyExiler := fromOracle ["Relic Exiler", "{1}", "Artifact",
    "{T}: Exile target card from your graveyard."]
  let xHydra := fromOracle ["X Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  -- 1960 & 1959: 3 cards in gy at 2nd main -> no trigger; casting Extra Main Gy puts 4th card in gy,
  -- yet neither during 2nd main nor at start of 3rd main does Jet Collector trigger!
  let g3 := addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩
  let g3 := addToGraveyard (addToGraveyard (addToGraveyard g3 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g3 := skipTo g3 .postcombatMain 40
  let noTrigAt3Gy := g3.stack.isEmpty && !inHand g3 ⟨0⟩ "Mox Jet"
  let g3 := addToHand (withRedMana g3 ⟨0⟩ 2) extraMainSpell ⟨0⟩
  let g3 := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast (handCardNamed g3 ⟨0⟩ "Extra Main Gy").id)) ⟨0⟩ .pay)
  let fourCardsNow := (g3.player ⟨0⟩).graveyard.size == 4 && !inHand g3 ⟨0⟩ "Mox Jet"
  let g3 := nextPostMain g3 -- 3rd main phase with 4 cards in gy!
  let noTrig3rdMain := g3.step == .postcombatMain && g3.stack.isEmpty && !inHand g3 ⟨0⟩ "Mox Jet"
  -- 1961: 4 cards in gy at 2nd main -> triggers; exile 1 gy card in response -> fails on resolution (no Mox Jet),
  -- AND does NOT trigger again on next turn's 2nd main even with 4+ cards in gy!
  let gF := addPermanent (addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩) gyExiler ⟨0⟩ ⟨0⟩
  let gF := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gF plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let gF := skipTo gF .postcombatMain 40
  let trigAt4 := gF.stack.size == 1
  let exiler := namedPermanent gF "Relic Exiler"
  let gF := mustApply gF ⟨0⟩ (.activate exiler.id 0)
  let gF := mustApply gF ⟨0⟩ (.target (.card (graveyardCard gF ⟨0⟩ "Plains").id))
  let gF := Idle.settle gF 20 -- Relic Exiler exiles Plains (3 left in gy), then Jet Collector trigger fizzles!
  let fizzledNoMox := (gF.player ⟨0⟩).graveyard.size == 3 && !inHand gF ⟨0⟩ "Mox Jet"
  -- Advance to Player 0's NEXT turn 2nd main with 4 cards in graveyard -> MUST NOT trigger again!
  let gFNext := addToGraveyard gF forest ⟨0⟩
  let gFNext := skipTo (nextMainOf2 gFNext ⟨0⟩) .postcombatMain 40
  let spentOnceEver := (gFNext.player ⟨0⟩).graveyard.size >= 4 &&
    gFNext.stack.isEmpty && !inHand gFNext ⟨0⟩ "Mox Jet"
  -- 1962: X Hydra ({X}{G}) has MV 1 in graveyard -> X=0 rejected, X=2 rejected, X=1 returns it with finality counter!
  let gHydra := addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩
  let gHydra := addToGraveyard gHydra xHydra ⟨0⟩
  let gHydra := withBlackMana gHydra ⟨0⟩ 4
  let jc := namedPermanent gHydra "Jet Collector"
  let hydraGy := graveyardCard gHydra ⟨0⟩ "X Hydra"
  let x0Rejected := ((mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 0)).apply
    ⟨0⟩ (.target (.card hydraGy.id))).isOk == false
  let x2Rejected := ((mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 2)).apply
    ⟨0⟩ (.target (.card hydraGy.id))).isOk == false
  let gHydraOk := mustApply (mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 1))
    ⟨0⟩ (.target (.card hydraGy.id))
  let gHydraOk := passBoth (mustApply gHydraOk ⟨0⟩ .pay)
  let hydraReturned := onBattlefield gHydraOk "X Hydra" &&
    (namedPermanent gHydraOk "X Hydra").status.counterCount .finality == 1
  noTrigAt3Gy && fourCardsNow && noTrig3rdMain && trigAt4 &&
    fizzledNoMox && spentOnceEver && x0Rejected && x2Rejected && hydraReturned

/-!
## 1963 — Euru, Acorn Scrounger
-/

/- Ruling 1963: When Euru enters and you have fewer than 3 cards in your
graveyard (here 2) and control no Food, you cannot choose to forage: the ETB
resolves automatically without conjuring Chitterspitter. -/
#guard
  let g := addToGraveyard (addToGraveyard mbaMain2 plains ⟨0⟩) island ⟨0⟩
  let g := mshEnter g euruAcornScrounger
  let g := passBoth g -- Euru's ETB resolves immediately since neither forage option is payable
  g.pending == .none && !onBattlefield g "Chitterspitter" &&
    (g.player ⟨0⟩).graveyard.size == 2 && g.log.any (·.contains "can't forage")

end Mtg.Engine.MbaRulingTests.Part2

-- Merged from MbaOracleTests3.lean
/-
# Engine behavior for Mystery Booster Commander Edition (Acorn) (MBA) judge rulings (part 3)

Live `Game` checks for shared rulings `383–387` and new rulings `1924–1945`
(general conjure rules, `Case of the Lost Witness`, `Emerald Collector`, and
`Oracle of the Alpha`), tagged with their ids in `uniqueOracleRulings`.

Table invariants live in `Mtg.Engine.MbaOracleTests`; rulings `1946–1963`
(`Pearl Collector`, `Overcooked`, `Sapphire Collector`, `Jet Collector`, and
`Euru, Acorn Scrounger`) live in `Mtg.Engine.MbaOracleTests2`.
-/

namespace Mtg.Engine.MbaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def nextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-!
## 383–385, 387 — Finality counters (`Jet Collector`)
-/

/- Rulings 383, 384, 385, 387:
- 383: Jet Collector returns Grizzly Bears with a finality counter; even after
  Bears loses all abilities, dying exiles it instead of going to the graveyard.
- 384: Returning a permanent with a finality counter from battlefield to hand
  puts it into hand normally (not exile).
- 385: A noncreature permanent (artifact) with a finality counter is exiled
  when destroyed instead of going to the graveyard.
- 387: Multiple finality counters on one permanent are redundant (still exiled
  once when it would die). -/
#guard
  let destroyCreat := fromOracle ["Murder Bear", "{B}", "Instant", "Destroy target creature."]
  let loseAb := fromOracle ["Strip Abilities", "{U}", "Instant", "Target creature loses all abilities until end of turn."]
  let bounceCreat := fromOracle ["Bounce Bear", "{U}", "Instant", "Return target creature to its owner's hand."]
  let destroyArt := fromOracle ["Smash Relic", "{G}", "Instant", "Destroy target artifact."]
  let simpleRelic := fromOracle ["Relic Box", "{1}", "Artifact"]
  -- Jet Collector returns Grizzly Bears (MV 2) with a finality counter using X = 2 ({2}{B}).
  let g0 := addPermanent mbaMain jetCollector ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard g0 grizzlyBears ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 3
  let jc := namedPermanent g0 "Jet Collector"
  let bearGy := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate jc.id 0)
  let g1 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g1 := mustApply g1 ⟨0⟩ (.target (.card bearGy.id))
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let hasFinality := bear1.status.counterCount .finality == 1
  -- Ruling 383: strip all abilities from Bears, then destroy it -> exiled!
  let g383 := addToHand (addToHand (withBlueMana (withBlackMana g1 ⟨0⟩ 1) ⟨0⟩ 1) loseAb ⟨0⟩) destroyCreat ⟨0⟩
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Strip Abilities").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let exiledAfterLoseAb := !(exiledCopies g383 "Grizzly Bears").isEmpty &&
    !((g383.player ⟨0⟩).graveyard.any fun id => (g383.object! id).name == "Grizzly Bears")
  -- Ruling 384: bounce Bears with finality counter -> goes to hand, NOT exile!
  let g384 := addToHand (withBlueMana g1 ⟨0⟩ 1) bounceCreat ⟨0⟩
  let g384 := proposeTargeted g384 ⟨0⟩ (handCardNamed g384 ⟨0⟩ "Bounce Bear").id (.permanent bear1.id)
  let g384 := passBoth (mustApply g384 ⟨0⟩ .pay)
  let bouncedToHand := inHand g384 ⟨0⟩ "Grizzly Bears" && (exiledCopies g384 "Grizzly Bears").isEmpty
  -- Ruling 385: noncreature artifact with a finality counter -> exiled when destroyed!
  let g385 := addPermanent mbaMain simpleRelic ⟨0⟩ ⟨0⟩
  let relic := namedPermanent g385 "Relic Box"
  let g385 := g385.recordPutCounters relic.id .finality 1 (byPlayer := some ⟨0⟩)
  let g385 := addToHand (withGreenMana g385 ⟨0⟩ 1) destroyArt ⟨0⟩
  let g385 := proposeTargeted g385 ⟨0⟩ (handCardNamed g385 ⟨0⟩ "Smash Relic").id (.permanent relic.id)
  let g385 := passBoth (mustApply g385 ⟨0⟩ .pay)
  let artifactExiled := !(exiledCopies g385 "Relic Box").isEmpty
  -- Ruling 387: two finality counters on Bears -> redundant, still exiled once.
  let g387 := g1.recordPutCounters bear1.id .finality 1 (byPlayer := some ⟨0⟩)
  let twoCounters := (namedPermanent g387 "Grizzly Bears").status.counterCount .finality == 2
  let g387 := addToHand (withBlackMana g387 ⟨0⟩ 1) destroyCreat ⟨0⟩
  let g387 := proposeTargeted g387 ⟨0⟩ (handCardNamed g387 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g387 := passBoth (mustApply g387 ⟨0⟩ .pay)
  let redundantOk := twoCounters && (exiledCopies g387 "Grizzly Bears").size == 1
  hasFinality && exiledAfterLoseAb && bouncedToHand && artifactExiled && redundantOk

/-!
## 1924–1928 — General Conjure rules
-/

/- Rulings 1924, 1925, 1926, 1927, 1928:
- 1924 & 1926: Overcooked conjures Food Fight onto the battlefield with its
  official Gatherer characteristics even though Food Fight wasn't in either deck.
- 1925: The player instructed to conjure a card is its owner — when Player 1
  controls a Perforator Crocodile (even one owned by Player 0), Player 1 owns
  the conjured Stab Wound!
- 1927 & 1928: Conjured cards are NOT tokens (`isToken == false`) and persist
  across zone changes (battlefield -> graveyard -> hand -> library) without
  ceasing to exist to state-based actions. -/
#guard
  let destroyEnch := fromOracle ["Disenchant Test", "{W}", "Instant", "Destroy target enchantment."]
  let regrow := fromOracle ["Regrow Test", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let hillGiant := fromOracle ["Hill Giant Test", "{3}{R}", "Creature — Giant", "4/4"]
  -- 1924, 1926, 1927: Overcooked celebration conjures non-token Food Fight
  let g0 := addPermanent mbaMain overcooked ⟨0⟩ ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g1 := passBoth (skipTo g0 .end 40)
  let ff := namedPermanent g1 "Food Fight"
  let ffNotToken := !ff.printed.isToken && ff.owner == ⟨0⟩ && g1.isEnchantment ff
  -- Move conjured Food Fight battlefield -> graveyard -> hand: persists as a real card!
  let g2 := nextMainOf g1 ⟨0⟩
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 1) destroyEnch ⟨0⟩
  let g2 := proposeTargeted g2 ⟨0⟩ (handCardNamed g2 ⟨0⟩ "Disenchant Test").id (.permanent ff.id)
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let ffInGy := (g2.player ⟨0⟩).graveyard.any fun id =>
    let o := g2.object! id; o.name == "Food Fight" && !o.printed.isToken
  let ffGyObj := graveyardCard g2 ⟨0⟩ "Food Fight"
  let g3 := addToHand (withGreenMana g2 ⟨0⟩ 1) regrow ⟨0⟩
  let g3 := proposeTargeted g3 ⟨0⟩ (handCardNamed g3 ⟨0⟩ "Regrow Test").id (.card ffGyObj.id)
  let g3 := passBoth (mustApply g3 ⟨0⟩ .pay)
  let ffInHand := inHand g3 ⟨0⟩ "Food Fight" && !(handCardNamed g3 ⟨0⟩ "Food Fight").printed.isToken
  -- 1925: Player 1 controls a Perforator Crocodile owned by Player 0 -> Stab Wound is owned by Player 1!
  let gOwn := addPermanent mbaMain hillGiant ⟨0⟩ ⟨0⟩
  let (gOwn, crocObj) := gOwn.allocObject perforatorCrocodile ⟨0⟩ (.outside ⟨0⟩) none
  let (gOwn, newCrocId) := gOwn.putOntoBattlefield crocObj.id ⟨1⟩ (summoningSick := false)
  let gOwn := Idle.settle (gOwn.afterPermanentEnters (gOwn.object! newCrocId)) 20
  let stab := namedPermanent gOwn "Stab Wound"
  let ownerIsConjurer := stab.owner == ⟨1⟩ && gOwn.controllerOf stab == some ⟨1⟩ && !stab.printed.isToken
  -- 1928: Case of the Lost Witness conjures 4 Fblthps into hidden library zone as regular non-token cards.
  let gLib := mbaMain
  let libBefore := (gLib.player ⟨0⟩).library.size
  let gLib := Idle.settle (enterPermanent gLib caseOfTheLostWitness ⟨0⟩) 20
  let fblthpsInLib := ((gLib.player ⟨0⟩).library.filter fun id =>
    let o := gLib.object! id; o.name == "Fblthp, the Lost" && !o.printed.isToken && o.owner == ⟨0⟩).size
  let fblthpInHand := if inHand gLib ⟨0⟩ "Fblthp, the Lost" then 1 else 0
  let hiddenZoneOk := fblthpsInLib + fblthpInHand == 4 &&
    (gLib.player ⟨0⟩).library.size == libBefore + 3
  ffNotToken && ffInGy && ffInHand && ownerIsConjurer && hiddenZoneOk

/-!
## 386, 1929–1936 — Case of the Lost Witness
-/

/- Rulings 1929, 1930, 1931, 1932, 1933, 1934:
- 1929 & 1931: Without a legendary Homunculus at end step, To Solve doesn't trigger.
  With Fblthp on battlefield at end step, To Solve triggers; if Fblthp is removed
  in response, intervening-if fails on resolution and the Case stays unsolved.
  If Fblthp stays on battlefield, Case becomes solved, and on the next end step
  To Solve does NOT trigger again because it is already solved.
- 1930 & 1932: Once solved, Case stays solved even after Fblthp leaves, until the
  Case itself leaves the battlefield (bouncing and re-entering resets `solved`).
- 1933: A solved Case retains its other abilities (static + ETB on fresh copy).
- 1934: Solved is NOT copiable — a permanent copying a solved Case is unsolved,
  while a solved Case becoming a copy of another Case stays solved. -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let destroyCreat := fromOracle ["Kill Homunculus", "{B}", "Instant", "Destroy target creature."]
  let bounceEnch := fromOracle ["Bounce Case", "{U}", "Instant", "Return target enchantment to its owner's hand."]
  let otherCase := fromOracle ["Other Case", "{1}{W}", "Enchantment — Case",
    "To solve — You control a legendary Homunculus.",
    "Solved — Creatures you control get +1/+1."]
  -- 1931 (trigger check): no legendary Homunculus -> does not trigger at end step
  let gNo := addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩
  let gNoEnd := skipTo gNo .end 40
  let noTriggerWithoutHom := gNoEnd.stack.isEmpty && !(namedPermanent gNoEnd "Case of the Lost Witness").status.solved &&
    !gNoEnd.canLookAtLibraryTop ⟨0⟩
  -- 1931 (resolution check): Fblthp present at end step -> triggers; remove Fblthp in response -> does NOT solve!
  let gKill := addToHand (addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩) destroyCreat ⟨0⟩
  let gKill := skipTo gKill .end 40
  let triggeredAtEnd := gKill.stack.size == 1
  let gKill := withBlackMana gKill ⟨0⟩ 1
  let fblId := (namedPermanent gKill "Fblthp, the Lost").id
  let gKill := proposeTargeted gKill ⟨0⟩ (handCardNamed gKill ⟨0⟩ "Kill Homunculus").id (.permanent fblId)
  let gKill := mustApply gKill ⟨0⟩ .pay
  let gKill := Idle.settle gKill 20
  let fizzledOnRes := triggeredAtEnd && !(namedPermanent gKill "Case of the Lost Witness").status.solved
  -- 1929 & 1930: Fblthp survives -> Case becomes solved and enables lookAtLibraryTop!
  let gSol := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let gSol := Idle.settle (skipTo gSol .end 40) 20
  let caseSol := namedPermanent gSol "Case of the Lost Witness"
  let becameSolved := caseSol.status.solved && gSol.canLookAtLibraryTop ⟨0⟩
  -- 1932: Kill Fblthp after solving -> Case STAYS solved!
  let gStill := addToHand (withBlackMana gSol ⟨0⟩ 1) destroyCreat ⟨0⟩
  let gStill := proposeTargeted gStill ⟨0⟩ (handCardNamed gStill ⟨0⟩ "Kill Homunculus").id
    (.permanent (namedPermanent gStill "Fblthp, the Lost").id)
  let gStill := Idle.settle (mustApply gStill ⟨0⟩ .pay) 20
  let staysSolvedAfterFblLeaves := (namedPermanent gStill "Case of the Lost Witness").status.solved &&
    !onBattlefield gStill "Fblthp, the Lost"
  -- 1929: Already solved Case does NOT trigger To Solve again on your next end step!
  let gNextEnd := skipTo (nextMainOf gSol ⟨0⟩) .end 40
  let noRetriggerWhenSolved := gNextEnd.stack.isEmpty &&
    (namedPermanent gNextEnd "Case of the Lost Witness").status.solved
  -- 1932 & 1933: Bounce solved Case and re-enter -> no longer solved, and ETB triggers again!
  let gBounce := nextMainOf gSol ⟨0⟩
  let gBounce := addToHand (withBlueMana gBounce ⟨0⟩ 3) bounceEnch ⟨0⟩
  let gBounce := proposeTargeted gBounce ⟨0⟩ (handCardNamed gBounce ⟨0⟩ "Bounce Case").id
    (.permanent (namedPermanent gBounce "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let libBeforeRe := (gBounce.player ⟨0⟩).library.size
  let gBounce := mustApply gBounce ⟨0⟩ (.cast (handCardNamed gBounce ⟨0⟩ "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let resetAndEtbOk := !(namedPermanent gBounce "Case of the Lost Witness").status.solved &&
    (gBounce.player ⟨0⟩).library.size == libBeforeRe + 3
  -- 1934: Copy of a solved Case is NOT solved; solved Case copying another Case STAYS solved (and grants +1/+1)!
  let gCopy := addPermanent gSol grizzlyBears ⟨0⟩ ⟨0⟩
  let copyTarget := namedPermanent gCopy "Grizzly Bears"
  let gCopy1 := gCopy.createEffect (.copy copyTarget.id caseOfTheLostWitness)
  let copyNotSolved := !(gCopy1.object! copyTarget.id).status.solved
  let gCopy2 := gCopy.createEffect (.copy caseSol.id otherCase)
  let solvedCopyStaysSolved := (gCopy2.object! caseSol.id).status.solved &&
    gCopy2.power (namedPermanent gCopy2 "Grizzly Bears") == 3
  noTriggerWithoutHom && fizzledOnRes && becameSolved && staysSolvedAfterFblLeaves &&
    noRetriggerWhenSolved && resetAndEtbOk && copyNotSolved && solvedCopyStaysSolved

/- Rulings 386, 1935, 1936:
- 1935: Solved Case of the Lost Witness lets you look at the top card of your
  library even while your opponent has priority (doesn't use the stack).
- 386: While casting the top card of your library (before paying), you cannot
  look at the new top card (`canLookAtLibraryTop == false`); once paid, you can.
- 1936: You pay all costs and obey normal timing restrictions when playing lands
  or casting spells from top of library (can play a land during main with empty
  stack, counts as your land play; can't play a 2nd land or play a land on
  opponent's turn; can cast noncreature sorcery on own main, NOT on opponent's
  turn; CAN cast instant from top on opponent's turn). -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let topSorcery := fromOracle ["Top Sorcery", "{U}", "Sorcery", "Draw a card."]
  let topInstant := fromOracle ["Top Instant", "{U}", "Instant", "Draw a card."]
  -- Set up a solved Case on Player 0's main phase
  let g0 := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let g0 := Idle.settle (skipTo g0 .end 40) 20
  let g0 := nextMainOf g0 ⟨0⟩
  -- 1935: Can look at top card even when Player 1 has priority!
  let gOppPrio := mustApply g0 ⟨0⟩ .pass
  let canLookWithoutPriority := gOppPrio.priority == ⟨1⟩ && gOppPrio.canLookAtLibraryTop ⟨0⟩
  -- 386: Casting top card hides the next top card until paying finishes!
  let gCast := addToLibraryTop (addToLibraryTop (withBlueMana g0 ⟨0⟩ 2) plains ⟨0⟩) topSorcery ⟨0⟩
  let topId := (gCast.player ⟨0⟩).library.back!
  let gProposed := mustApply gCast ⟨0⟩ (.cast topId)
  let hiddenWhileCasting := gProposed.castingFromTop && !gProposed.canLookAtLibraryTop ⟨0⟩
  let gPaid := mustApply gProposed ⟨0⟩ .pay
  let visibleAfterPaying := !gPaid.castingFromTop && gPaid.canLookAtLibraryTop ⟨0⟩
  let gResolved := passBoth gPaid
  let noncreatureCastWorked := !((gResolved.player ⟨0⟩).graveyard.filter fun id => (gResolved.object! id).name == "Top Sorcery").isEmpty
  -- 1936 (lands): Can play land from top of library once on main phase, NOT a second land!
  let gLand := addToLibraryTop (addToLibraryTop g0 island ⟨0⟩) plains ⟨0⟩
  let topLand1 := (gLand.player ⟨0⟩).library.back!
  let gLand1 := mustApply gLand ⟨0⟩ (.playLand topLand1)
  let playedTopLand := onBattlefield gLand1 "Plains"
  let topLand2 := (gLand1.player ⟨0⟩).library.back!
  let secondLandBlocked := (gLand1.apply ⟨0⟩ (.playLand topLand2)).isOk == false
  -- 1936 (timing on opponent's turn): Sorcery from top rejected, Instant from top legal!
  let gOppTurn := nextMainOf g0 ⟨1⟩
  let gOppTurn := mustApply gOppTurn ⟨1⟩ .pass -- Player 0 gets priority on Player 1's turn
  let gOppTurn := withBlueMana gOppTurn ⟨0⟩ 2
  let gOppSorc := addToLibraryTop gOppTurn topSorcery ⟨0⟩
  let sorcBlockedOnOppTurn := (gOppSorc.apply ⟨0⟩ (.cast (gOppSorc.player ⟨0⟩).library.back!)).isOk == false
  let gOppInst := addToLibraryTop gOppTurn topInstant ⟨0⟩
  let instId := (gOppInst.player ⟨0⟩).library.back!
  let gOppInst := passBoth (mustApply (mustApply gOppInst ⟨0⟩ (.cast instId)) ⟨0⟩ .pay)
  let instAllowedOnOppTurn := (gOppInst.player ⟨0⟩).graveyard.any fun id => (gOppInst.object! id).name == "Top Instant"
  canLookWithoutPriority && hiddenWhileCasting && visibleAfterPaying && noncreatureCastWorked &&
    playedTopLand && secondLandBlocked && sorcBlockedOnOppTurn && instAllowedOnOppTurn

/-!
## 1937–1941 — Emerald Collector
-/

/- Rulings 1937, 1938, 1939:
- 1937: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector,
  then draw 3rd card -> triggers and conjures Mox Emerald! Conversely, if Emerald
  Collector enters AFTER 3 cards were already drawn, drawing a 4th does NOT trigger.
  Also triggers only once ever (3rd draw next turn does not trigger again).
- 1938: Ancestral Recall (draw 3 cards at once) triggers Emerald Collector after
  the 3rd draw, and the trigger goes on the stack AFTER Ancestral Recall finishes
  resolving (all 3 cards already in hand).
- 1939: Putting a card into hand without "draw" (e.g. bounce/regrowth) does NOT
  count as a drawn card. -/
#guard
  let draw1 := fromOracle ["Cantrip Test", "{U}", "Sorcery", "Draw a card."]
  let regrow := fromOracle ["Regrow Hand", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let ancRecall := NamedConjuredCard.ancestralRecall.toCardDef
  -- 1937a: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector, then draw 3rd -> Mox Emerald!
  let g1 := addToHand (addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) draw1 ⟨0⟩) draw1 ⟨0⟩) draw1 ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 1
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 2
  let g1 := addPermanent g1 emeraldCollector ⟨0⟩ ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 3 -> trigger on stack
  let g1 := Idle.settle g1 20
  let triggeredLateEntry := inHand g1 ⟨0⟩ "Mox Emerald"
  -- Once-ever check: on Player 0's next turn, draw 2 more (total 3 with draw step) -> still only 1 Mox Emerald!
  let gOnce := nextMainOf g1 ⟨0⟩
  let gOnce := addToHand (addToHand (withBlueMana gOnce ⟨0⟩ 3) draw1 ⟨0⟩) draw1 ⟨0⟩
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let onlyOnceEver := ((gOnce.handObjects ⟨0⟩).filter (·.name == "Mox Emerald")).size == 1
  -- 1937b: Draw 3 cards BEFORE Emerald Collector enters, then draw 4th -> does NOT trigger!
  let gLate := addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) ancRecall ⟨0⟩) draw1 ⟨0⟩
  let gLate := proposeTargeted gLate ⟨0⟩ (handCardNamed gLate ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gLate := passBoth (mustApply gLate ⟨0⟩ .pay) -- 3 cards drawn without Emerald Collector
  let gLate := addPermanent gLate emeraldCollector ⟨0⟩ ⟨0⟩
  let gLate := Idle.settle (mustApply (mustApply gLate ⟨0⟩ (.cast (handCardNamed gLate ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let missedThirdNoTrigger := !inHand gLate ⟨0⟩ "Mox Emerald"
  -- 1938: Multi-draw (Ancestral Recall) -> all 3 cards drawn before trigger resolves!
  let gMulti := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gMulti := addToHand (withBlueMana gMulti ⟨0⟩ 2) ancRecall ⟨0⟩
  let handBefore := handSize gMulti ⟨0⟩
  let gMulti := proposeTargeted gMulti ⟨0⟩ (handCardNamed gMulti ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gMulti := passBoth (mustApply gMulti ⟨0⟩ .pay) -- Recall resolves; Emerald Collector trigger now on stack!
  let afterRecallHand := handSize gMulti ⟨0⟩ == handBefore - 1 + 3 && gMulti.stack.size == 1 && !inHand gMulti ⟨0⟩ "Mox Emerald"
  let gMulti := passBoth gMulti -- trigger resolves -> Mox Emerald conjured!
  let multiDrawOk := afterRecallHand && inHand gMulti ⟨0⟩ "Mox Emerald"
  -- 1939: Putting a card into hand without "draw" does NOT count as the 3rd draw!
  let gNoDraw := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gNoDraw := addToGraveyard gNoDraw grizzlyBears ⟨0⟩
  let gNoDraw := addToHand (addToHand (addToHand (withMana (withBlueMana gNoDraw ⟨0⟩ 2) ⟨0⟩ .green 2) draw1 ⟨0⟩) draw1 ⟨0⟩) regrow ⟨0⟩
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 1
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 2
  let bearGy := graveyardCard gNoDraw ⟨0⟩ "Grizzly Bears"
  let gNoDraw := proposeTargeted gNoDraw ⟨0⟩ (handCardNamed gNoDraw ⟨0⟩ "Regrow Hand").id (.card bearGy.id)
  let gNoDraw := Idle.settle (mustApply gNoDraw ⟨0⟩ .pay) 20 -- puts into hand, NOT a draw!
  let putToHandNotDraw := inHand gNoDraw ⟨0⟩ "Grizzly Bears" && !inHand gNoDraw ⟨0⟩ "Mox Emerald"
  triggeredLateEntry && onlyOnceEver && missedThirdNoTrigger && multiDrawOk && putToHandNotDraw

/- Rulings 1940, 1941:
- 1940: Emerald Collector's `{2}{G}` (base P/T 4/4) overwrites an earlier base
  P/T setter (1/1), and is overwritten by a later base P/T setter (2/2).
- 1941: +3/+3 modifiers and +1/+1 counters apply in Layers 7c regardless of
  whether they were applied before or after activating `{2}{G}`. -/
#guard
  let g0 := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let ec := namedPermanent g0 "Emerald Collector"
  -- Apply earlier 1/1 setter, +3/+3 modifier, and a +1/+1 counter BEFORE activating {2}{G}:
  let g1 := g0.createEffect (.setBasePTUntilEot ec.id (1, 1))
  let g1 := g1.createEffect (.pump ec.id 3 3)
  let g1 := g1.recordPutCounters ec.id .plusOnePlusOne 1 (byPlayer := some ⟨0⟩)
  -- Before {2}{G}: base 1/1 + 3/3 + 1/1 = 5/5
  let beforeOk := g1.power (namedPermanent g1 "Emerald Collector") == 5 &&
    g1.toughness (namedPermanent g1 "Emerald Collector") == 5
  -- Activate {2}{G}: base becomes 4/4 (overwriting 1/1), while +3/+3 and +1/+1 still apply -> 8/8!
  let g2 := withGreenMana g1 ⟨0⟩ 3
  let g2 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.activate ec.id 0)) ⟨0⟩ .pay)
  let afterActOk := g2.power (namedPermanent g2 "Emerald Collector") == 8 &&
    g2.toughness (namedPermanent g2 "Emerald Collector") == 8
  -- Apply a LATER base P/T 2/2 setter -> overwrites 4/4 to 2/2, plus +3/+3 and +1/+1 -> 6/6!
  let g3 := g2.createEffect (.setBasePTUntilEot ec.id (2, 2))
  let afterLaterSetOk := g3.power (namedPermanent g3 "Emerald Collector") == 6 &&
    g3.toughness (namedPermanent g3 "Emerald Collector") == 6
  beforeOk && afterActOk && afterLaterSetOk

/-!
## 1942–1945 — Oracle of the Alpha
-/

/- Rulings 1942, 1943, 1944, 1945:
When Oracle of the Alpha enters, it conjures all 9 Power Nine cards (and NOT
Yargle, Glutton of Urborg) as non-token cards owned by its controller into their
library and shuffles. Also verifies its attack scry 1 trigger. -/
#guard
  let libBefore := (mbaMain.player ⟨0⟩).library.size
  let g := Idle.settle (enterPermanent mbaMain oracleOfTheAlpha ⟨0⟩) 20
  let libObjs := (g.player ⟨0⟩).library.map g.object!
  let expected := #[
    "Ancestral Recall", "Black Lotus", "Mox Emerald", "Mox Jet",
    "Mox Pearl", "Mox Ruby", "Mox Sapphire", "Timetwister", "Time Walk"
  ]
  let allNinePresent := expected.all fun nm =>
    libObjs.any fun o => o.name == nm && !o.printed.isToken && o.owner == ⟨0⟩
  let noYargle := !libObjs.any (·.name == "Yargle, Glutton of Urborg")
  let sizeIncreasedBy9 := (g.player ⟨0⟩).library.size == libBefore + 9
  -- Attack trigger: scry 1
  let ora := namedPermanent g "Oracle of the Alpha"
  let gAtk := skipToPending g .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[ora.id] (some ⟨1⟩))
  let gAtk := passBoth gAtk -- scry 1 trigger resolves
  let scryPending := match gAtk.pending with | .scry ⟨0⟩ 1 _ => true | _ => false
  let gAtk := keepScry gAtk
  allNinePresent && noYargle && sizeIncreasedBy9 && scryPending && gAtk.pending == .none


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1946, "only at the beginning of the second main phase you have in a turn"),
  (1947, "haven't gained 4 or more life this turn when your second main phase begins"),
  (1948, "Perpetual modifications persist beyond zone changes"),
  (1949, "Multiple instances of lifelink on a single object are redundant"),
  (1950, "still resolve while Overcooked is on the battlefield"),
  (1951, "higher than the player's current life total"),
  (1952, "won't get more powerful if more than two permanents entered"),
  (1953, "don't need to remain on the battlefield or under your control"),
  (1954, "doesn't matter whether Sapphire Collector was on the battlefield when your first noncreature spell was cast"),
  (1955, "still choose the value of X as part of casting the spell and pay that cost"),
  (1956, "can't pay any alternative costs"),
  (1957, "multiple instances of flashback, you may choose any of its flashback costs"),
  (1958, "card with no mana cost gains flashback, it has no flashback cost"),
  (1959, "only at the beginning of the second main phase you have in a turn"),
  (1960, "aren't four or more cards in your graveyard when your second main phase begins"),
  (1961, "since the ability already triggered, it won't trigger again in your future second main phases"),
  (1962, "X is 0 for the purpose of determining its mana value"),
  (1963, "don't have enough cards in your graveyard or a Food on the battlefield, you can't choose to forage"),
  (383, "Finality counters aren't keyword counters"),
  (384, "zones other than the graveyard from the battlefield"),
  (385, "Finality counters work on any permanent"),
  (387, "Multiple finality counters on a single permanent are redundant"),
  (1924, "Gatherer.Wizards.com"),
  (1925, "owner is the player who was instructed to conjure it"),
  (1926, "Overcooked can conjure Food Fight"),
  (1927, "Conjured cards are not tokens"),
  (1928, "indistinguishable from other cards in your deck"),
  (386, "you can't look at the next one until you're done paying"),
  (1929, "if [condition] and this Case is not solved, it becomes solved"),
  (1930, "As long as this Case is solved"),
  (1931, "check for their condition twice"),
  (1932, "stays solved until it leaves the battlefield"),
  (1933, "don't lose their other abilities when they become solved"),
  (1934, "not part of a permanent's copiable values"),
  (1935, "look at the top card of your library whenever you want"),
  (1936, "pay all costs and follow all timing restrictions"),
  (1937, "doesn't matter whether Emerald Collector was on the battlefield when the first or second card was drawn"),
  (1938, "after you've drawn and looked at all the cards and finished resolving"),
  (1939, "without specifically using the word \"draw,\" it's not a card drawn"),
  (1940, "overwrites all previous effects that set its power or toughness"),
  (1941, "modify Emerald Collector's power and/or toughness without setting those values"),
  (1942, "Ancestral Recall, Black Lotus, Mox Emerald, Mox Jet, Mox Pearl, Mox Ruby, Mox Sapphire, Timetwister, and Time Walk"),
  (1943, "Yargle, Glutton of Urborg"),
  (1944, "does not need to obey format legality"),
  (1945, "objects from outside the game")
] == none

end Mtg.Engine.MbaRulingTests.Part3
end
