import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-!
# Tokens, sequenced resolution effects, and Sagas.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests.Idle


/-- Thranduil copies `{T}: Add {G}` from Llanowar Elves in the graveyard. -/
def thranduilWithLlanowarGy : Game :=
  let g := addPermanent afterDraw thranduilTheElvenking ⟨0⟩ ⟨0⟩
  addToGraveyard g llanowarElves ⟨0⟩

#guard
  let o := namedPermanent thranduilWithLlanowarGy "Thranduil, the Elvenking"
  (thranduilWithLlanowarGy.manaAbilitiesOf o).contains (.colored .green) &&
    !o.printed.manaAbilities.contains (.colored .green)

def thranduilTappedForCopiedGreen : Game :=
  match thranduilWithLlanowarGy.tapForMana ⟨0⟩
      (namedPermanent thranduilWithLlanowarGy "Thranduil, the Elvenking").id
      (.colored .green) with
  | .ok g => g
  | .error e => panic! e

#guard
  (thranduilTappedForCopiedGreen.player ⟨0⟩).manaPool.get (.colored .green) == 1 &&
    (namedPermanent thranduilTappedForCopiedGreen "Thranduil, the Elvenking").status.tapped

/-!
# Supported Saga cards (CR 715)

Catalog Sagas store structured chapter `Effect`s. Entering a Saga puts a lore
counter on it and the matching chapter goes on the stack.
-/

def catalogSagasImplemented : Bool :=
  #[burnBurnTreeAndFern, downInTheValley, downDownToGoblinTown,
    oldFatSpiderCanTSeeMe, roadsGoEverEverOn, rollRollRollRoll,
    theMistyMountainsCold, theMountainKingSReturn].all (fun c =>
      let chs := c.sagaChapters
      !chs.isEmpty &&
        chs.all (fun ch =>
          ch.effect.body != .noop &&
            (ch.chapterNumbers?.map (!·.isEmpty)).getD false))

#guard catalogSagasImplemented
#guard burnBurnTreeAndFern.finalChapterNumber == 4
#guard theMountainKingSReturn.finalChapterNumber == 3
#guard (burnBurnTreeAndFern.sagaChapters.filter (fun ch => (ch.chapterNumbers?.map (·.contains 3)).getD false)).size == 1
#guard (burnBurnTreeAndFern.sagaChapters.filter (fun ch => (ch.chapterNumbers?.map (·.contains 4)).getD false)).size == 1

/-- Put `card` onto the battlefield and run its enters/chapter triggers. -/
def enterSaga (g : Game) (card : CardDef) : Game :=
  let (g, obj) := g.allocObject card ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId) |>.receivePriority ⟨0⟩

def burnChapterI : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  settle (enterSaga g burnBurnTreeAndFern) 24

#guard
  (namedPermanent burnChapterI "Burn, Burn, Tree and Fern").status.lore == 1 &&
    !burnChapterI.battlefield.any (fun o => o.name == "Gray Ogre") &&
    (namedGraveyardCard burnChapterI ⟨1⟩ "Gray Ogre").zone == .graveyard ⟨1⟩ &&
    burnChapterI.log.any (fun s => mentions s "deals 6 damage to Gray Ogre") &&
    burnChapterI.log.any (fun s => mentions s "gets a lore counter") &&
    burnChapterI.log.any (fun s => mentions s "saga chapter")

def burnChapterII : Game :=
  let g := addPermanent burnChapterI wayfarersBauble ⟨1⟩ ⟨1⟩
  addSagaLore g "Burn, Burn, Tree and Fern"

#guard
  (namedPermanent burnChapterII "Burn, Burn, Tree and Fern").status.lore == 2 &&
    !burnChapterII.battlefield.any (fun o => o.name == "Wayfarer's Bauble") &&
    burnChapterII.log.any (fun s => mentions s "is destroyed")

def burnChapterIII : Game :=
  addSagaLore burnChapterII "Burn, Burn, Tree and Fern"

#guard
  (namedPermanent burnChapterIII "Burn, Burn, Tree and Fern").status.lore == 3 &&
    (burnChapterIII.player ⟨0⟩).manaPool.get (.colored .red) == 1

def burnChapterIV : Game :=
  addSagaLore burnChapterIII "Burn, Burn, Tree and Fern"

#guard
  !burnChapterIV.battlefield.any (fun o => o.name == "Burn, Burn, Tree and Fern") &&
    (burnChapterIV.player ⟨0⟩).manaPool.get (.colored .red) == 2 &&
    burnChapterIV.log.any (fun s => mentions s "CR 715.4")

def valleyChapterI : Game :=
  let g := addToLibraryTop afterDraw forest ⟨0⟩
  settle (enterSaga g downInTheValley) 24

#guard
  (valleyChapterI.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (valleyChapterI.player ⟨0⟩).hand.any (fun id =>
      isBasicLandCard (valleyChapterI.object! id).printed) &&
    (namedPermanent valleyChapterI "Down in the Valley").status.lore == 1

def valleyLandfall : Game :=
  let g := addSagaLore valleyChapterI "Down in the Valley"
  let (g, f) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield f.id ⟨0⟩ (summoningSick := false)
  g.afterLandEnters (g.object! newId) |>.receivePriority ⟨0⟩ |> (settle · 24)

#guard
  valleyLandfall.battlefield.any (fun o =>
    o.name == "Elf" && o.printed.isToken) &&
    (valleyLandfall.triggeredAbilities (namedPermanent valleyLandfall "Down in the Valley")).size ==
      downInTheValley.triggeredAbilities.size + 1

def valleyElvesPumped : Game :=
  let g := addPermanent valleyLandfall llanowarElves ⟨0⟩ ⟨0⟩
  addSagaLore g "Down in the Valley"

#guard
  let elf := namedPermanent valleyElvesPumped "Llanowar Elves"
  valleyElvesPumped.power elf == 2 && valleyElvesPumped.hasVigilance elf

def goblinTownChapterI : Game :=
  settle (enterSaga afterDraw downDownToGoblinTown) 24

#guard
  (goblinTownChapterI.player ⟨1⟩).hand.size ==
    (afterDraw.player ⟨1⟩).hand.size - 1 &&
    goblinTownChapterI.log.any (fun s => mentions s "reveals")

def goblinTownAmass : Game :=
  addSagaLore goblinTownChapterI "Down, Down to Goblin-town"

#guard
  goblinTownAmass.battlefield.any (fun o => o.name == "Goblin Army") &&
    (namedPermanent goblinTownAmass "Goblin Army").status.plusOnePlusOne == 1

def goblinTownDrain : Game :=
  addSagaLore goblinTownAmass "Down, Down to Goblin-town"

#guard
  (goblinTownDrain.player ⟨1⟩).life == (goblinTownAmass.player ⟨1⟩).life - 1 &&
    (goblinTownDrain.player ⟨0⟩).life == (goblinTownAmass.player ⟨0⟩).life + 1

def spiderHexproof : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  settle (enterSaga g oldFatSpiderCanTSeeMe) 24

#guard
  spiderHexproof.hasHexproof (namedPermanent spiderHexproof "Llanowar Elves") &&
    (spiderHexproof.hexproofGrantedBy (namedPermanent spiderHexproof "Llanowar Elves")).size == 1

def spiderPrevent : Game :=
  let g := addPermanent spiderHexproof grayOgre ⟨1⟩ ⟨1⟩
  addSagaLore g "Old Fat Spider Can't See Me"

#guard
  (spiderPrevent.preventDamageGrantedBy (namedPermanent spiderPrevent "Gray Ogre")).size == 1 &&
    (spiderPrevent.replaceDamage 1 (src? := some (namedPermanent spiderPrevent "Gray Ogre"))).prevented

def spiderPreventedDamage : Game :=
  spiderPrevent.dealDamageFrom "Gray Ogre"
    (namedPermanent spiderPrevent "Llanowar Elves") 1
    (source := some (namedPermanent spiderPrevent "Gray Ogre"))

#guard
  (namedPermanent spiderPreventedDamage "Llanowar Elves").status.damage == 0 &&
    spiderPreventedDamage.log.any (fun s => mentions s "is prevented")

def spiderDraw : Game :=
  addSagaLore spiderPrevent "Old Fat Spider Can't See Me"

#guard
  (spiderDraw.player ⟨0⟩).hand.size == (spiderPrevent.player ⟨0⟩).hand.size + 1

def spiderLeaves : Game :=
  addSagaLore spiderDraw "Old Fat Spider Can't See Me"

#guard
  !spiderLeaves.battlefield.any (fun o => o.name == "Old Fat Spider Can't See Me") &&
    !spiderLeaves.hasHexproof (namedPermanent spiderLeaves "Llanowar Elves") &&
    !(spiderLeaves.replaceDamage 1 (src? := some (namedPermanent spiderLeaves "Gray Ogre"))).prevented

def roadsChapterI : Game :=
  let g := addToLibraryTop (addToLibraryTop afterDraw plains ⟨0⟩) plains ⟨0⟩
  settle (enterSaga g roadsGoEverEverOn) 24

#guard
  (roadsChapterI.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + 2 &&
    (namedPermanent roadsChapterI "Roads Go Ever, Ever On").leaveTriggerExile.size == 2 &&
    (namedPermanent roadsChapterI "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsReturn : Game :=
  addSagaLore roadsChapterI "Roads Go Ever, Ever On"

#guard
  (roadsReturn.player ⟨0⟩).hand.any (fun id =>
    (roadsReturn.object! id).name == "Plains") &&
    (namedPermanent roadsReturn "Roads Go Ever, Ever On").leaveTriggerExile.size == 1 &&
    (namedPermanent roadsReturn "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsChapterIII : Game :=
  addSagaLore roadsReturn "Roads Go Ever, Ever On"

#guard
  ((roadsChapterIII.player ⟨0⟩).hand.filter (fun id =>
    (roadsChapterIII.object! id).name == "Plains")).size == 2 &&
    (namedPermanent roadsChapterIII "Roads Go Ever, Ever On").leaveTriggerExile.isEmpty &&
    (namedPermanent roadsChapterIII "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsChapterIV : Game :=
  addSagaLore roadsChapterIII "Roads Go Ever, Ever On"

#guard
  !roadsChapterIV.battlefield.any (fun o => o.name == "Roads Go Ever, Ever On") &&
    (roadsChapterIV.delayedTriggers.filter (fun dt => dt.controller == ⟨0⟩ &&
      (match dt.kind with | .onAttackThisTurn _ => true | _ => false))).size == 1 &&
    roadsChapterIV.log.any (fun s => mentions s "CR 715.4")

def roadsAttackPump : Game :=
  let g := addPermanent roadsChapterIV llanowarElves ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g plains
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Llanowar Elves").id])
  settle g 24

#guard
  roadsAttackPump.power (namedPermanent roadsAttackPump "Llanowar Elves") == 2 &&
    roadsAttackPump.toughness (namedPermanent roadsAttackPump "Llanowar Elves") == 2

def rollBlink : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := settle (enterSaga g rollRollRollRoll) 24
  g

#guard
  !rollBlink.battlefield.any (fun o => o.name == "Llanowar Elves") &&
    rollBlink.delayedTriggers.size == 1

def rollReturned : Game :=
  settle (rollBlink.beginStep .end) 24

#guard
  rollReturned.battlefield.any (fun o => o.name == "Llanowar Elves") &&
    rollReturned.log.any (fun s => mentions s "beginning of end step")

def mistyTreasures : Game :=
  let g := settle (enterSaga afterDraw theMistyMountainsCold) 24
  let g := addSagaLore g "The Misty Mountains Cold"
  let g := addSagaLore g "The Misty Mountains Cold"
  addSagaLore g "The Misty Mountains Cold"

#guard
  !mistyTreasures.battlefield.any (fun o => o.name == "The Misty Mountains Cold") &&
    mistyTreasures.battlefield.any (fun o => o.name == "Dragon") &&
    (mistyTreasures.battlefield.filter (fun o => o.name == "Treasure")).size == 4 &&
    (namedPermanent mistyTreasures "Dragon").printed.power == some (.fixed 6)

def mountainKingRecruit : Game :=
  settle (enterSaga afterDraw theMountainKingSReturn) 24

#guard
  mountainKingRecruit.log.any (fun s => mentions s "discards") &&
    (namedPermanent mountainKingRecruit "The Mountain-king's Return").status.lore == 1

def mountainKingReturn : Game :=
  let g := addToGraveyard mountainKingRecruit llanowarElves ⟨0⟩
  addSagaLore g "The Mountain-king's Return"

#guard
  mountainKingReturn.battlefield.any (fun o => o.name == "Llanowar Elves")

def mountainKingPlusOne : Game :=
  addSagaLore mountainKingReturn "The Mountain-king's Return"

#guard
  !mountainKingPlusOne.battlefield.any (fun o =>
    o.name == "The Mountain-king's Return") &&
    (namedPermanent mountainKingPlusOne "Llanowar Elves").status.plusOnePlusOne == 1 &&
    mountainKingPlusOne.log.any (fun s => mentions s "CR 715.4")

/-- A later first-main lore counter advances a Saga that entered this turn. -/
def loreAfterFirstMain : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let g := settle (enterSaga g burnBurnTreeAndFern) 24
  let g := skipTo g .end 80
  let g := passBoth g
  let g := skipTo g .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard
  loreAfterFirstMain.battlefield.any (fun o =>
    o.name == "Burn, Burn, Tree and Fern" && o.status.lore ≥ 2)

/-- Counter-unless-pays is `unlessPays` of a counter. Declining still counters. -/
def counterUnlessPaysOnBolt : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩ (Effect.counterUnlessPays 4) #[Target.card spellId]

#guard
  match counterUnlessPaysOnBolt.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true (some _)) ..) =>
    p == ⟨1⟩ && cs.mana == ManaCost.ofGeneric 4
  | _ => false

def counterUnlessPaysDeclined : Game :=
  match counterUnlessPaysOnBolt.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply counterUnlessPaysOnBolt p .decline
  | _ => counterUnlessPaysOnBolt

#guard counterUnlessPaysDeclined.objects.any (fun o =>
  o.name == "Lightning Bolt" && o.zone == .graveyard ⟨1⟩)

/-- Any instruction can sit under `unlessPays`. Declining destroys; paying doesn't. -/
def unlessPaysDestroyAsked : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let id := (namedPermanent g "Gray Ogre").id
  g.applyEffect ⟨0⟩ (Effect.mkSpell .creature
      (.unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 2) (Instruction.destroy (.target 0))))
    #[Target.permanent id]

#guard
  match unlessPaysDestroyAsked.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true _) ..) =>
    p == ⟨1⟩ && cs.mana == ManaCost.ofGeneric 2 && unlessPaysDestroyAsked.topInterp?.isSome
  | _ => false

def unlessPaysDestroyDeclined : Game :=
  match unlessPaysDestroyAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply unlessPaysDestroyAsked p .decline
  | _ => unlessPaysDestroyAsked

#guard unlessPaysDestroyDeclined.objects.any (fun o =>
  o.name == "Gray Ogre" && o.zone == .graveyard ⟨1⟩)
#guard unlessPaysDestroyDeclined.topInterp?.isNone

def unlessPaysDestroyPaid : Game :=
  let g := withRedMana unlessPaysDestroyAsked ⟨1⟩ 2
  match g.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply g p .payGeneric
  | _ => g

#guard unlessPaysDestroyPaid.battlefield.any (fun o => o.name == "Gray Ogre")
#guard (unlessPaysDestroyPaid.player ⟨1⟩).manaPool.isEmpty

/-- Putting a creature on top or bottom is `or` of those two placements.
The owner chooses, and that choice applies the selected resolution. -/
def ownerLibraryChoice : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ Effect.putOnTopOrBottom #[Target.permanent bear.id]

#guard
  match ownerLibraryChoice.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp true _ id ..) ..)) =>
    p == ⟨1⟩ && id == some (namedPermanent ownerLibraryChoice "Grizzly Bears").id &&
      ownerLibraryChoice.topInterp?.isSome
  | _ => false

def ownerLibraryTop : Game :=
  mustApply ownerLibraryChoice ⟨1⟩ .chooseTop

#guard
  ownerLibraryTop.topInterp?.isNone &&
    ((ownerLibraryTop.player ⟨1⟩).library.back?.map fun id =>
      (ownerLibraryTop.object! id).name) == some "Grizzly Bears" &&
    !ownerLibraryTop.battlefield.any (fun o => o.name == "Grizzly Bears")

def ownerLibraryBottom : Game :=
  mustApply ownerLibraryChoice ⟨1⟩ .chooseBottom

#guard
  ((ownerLibraryBottom.player ⟨1⟩).library[0]?.map fun id =>
    (ownerLibraryBottom.object! id).name) == some "Grizzly Bears"

/-- `ifCond` resolves its instruction only when the target has the subtype. -/
def ifDwarfPumped : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.pumpFixed (.target 0) 1 1)))
    #[Target.permanent id]

#guard ifDwarfPumped.power (namedPermanent ifDwarfPumped "Bofur, Reliable Guardian") == 2

def ifScoutPumped : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .scout))))
        (Instruction.pumpFixed (.target 0) 3 0)))
    #[Target.permanent id]

#guard ifScoutPumped.power (namedPermanent ifScoutPumped "Bofur, Reliable Guardian") == 4

def ifDwarfSkipsBear : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.pumpFixed (.target 0) 1 1)))
    #[Target.permanent id]

#guard ifDwarfSkipsBear.power (namedPermanent ifDwarfSkipsBear "Grizzly Bears") == 2

/-- `optional` asks before resolving its instruction. Declining skips it. -/
def mayGainLifeAsked : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.gainLifeFixed 3))) #[]

#guard
  match mayGainLifeAsked.pending with
  | .resolutionChoice p (.chooseBool ..) =>
    p == ⟨0⟩ && mayGainLifeAsked.topInterp?.isSome &&
      mayGainLifeAsked.actor == some ⟨0⟩
  | _ => false
#guard
  match Agent.choose mayGainLifeAsked ⟨0⟩ with
  | some .accept => true
  | _ => false
#guard
  let g := afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.loseLifeFixed 1 .you))) #[]
  match Agent.choose g ⟨0⟩ with
  | some .decline => true
  | _ => false

def mayGainLifeDeclined : Game :=
  mustApply mayGainLifeAsked ⟨0⟩ .decline

#guard
  (mayGainLifeDeclined.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    mayGainLifeDeclined.pending == .none &&
    mayGainLifeDeclined.topInterp?.isNone

def mayGainLifeAccepted : Game :=
  mustApply mayGainLifeAsked ⟨0⟩ .accept

#guard
  (mayGainLifeAccepted.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    mayGainLifeAccepted.pending == .none &&
    mayGainLifeAccepted.topInterp?.isNone

#guard
  match mayGainLifeAsked.apply ⟨1⟩ .accept with
  | .error msg => mentions msg "Only Chandra may accept"
  | .ok _ => false

/-- `ifCond` of `optional` asks only when the target has the subtype. -/
def mayIfDwarfAsked : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.may .you none (Instruction.gainLifeFixed 2))))
    #[Target.permanent id]

#guard
  match mayIfDwarfAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩
  | _ => false

#guard
  let accepted := mustApply mayIfDwarfAsked ⟨0⟩ .accept
  (accepted.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (2 : Int)

def mayIfDwarfSkipsBear : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.may .you none (Instruction.gainLifeFixed 2))))
    #[Target.permanent id]

#guard
  mayIfDwarfSkipsBear.pending == .none &&
    (mayIfDwarfSkipsBear.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life

/-- `ifCond` resolves the true branch when the condition holds, and the false
branch otherwise. -/
def ifElseDwarfGainsLife : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (.ifCond (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.gainLifeFixed 3) (Instruction.drawFixed 1)))
    #[Target.permanent id]

#guard
  (ifElseDwarfGainsLife.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    (ifElseDwarfGainsLife.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size

def ifElseBearDraws : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (.ifCond (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.gainLifeFixed 3) (Instruction.drawFixed 1)))
    #[Target.permanent id]

#guard
  (ifElseBearDraws.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (ifElseBearDraws.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1

/-- `ifCond` on mana value uses the targeted spell's mana value. -/
def ifElseMvAtMostDraws : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .spell
      (.ifCond (.exists (.filter (.target 0) (.stat .manaValue .le (.const 1))))
        (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)))
    #[Target.card spellId]

#guard
  (ifElseMvAtMostDraws.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (ifElseMvAtMostDraws.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life

def ifElseMvAboveGainsLife : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .spell
      (.ifCond (.exists (.filter (.target 0) (.stat .manaValue .le (.const 0))))
        (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)))
    #[Target.card spellId]

#guard
  (ifElseMvAboveGainsLife.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (ifElseMvAboveGainsLife.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int)

/-- `chooseModes (chooseAtResolution := true)` applies whichever option is chosen. -/
def spellOrAsked : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.chooseModes {
        modes := #[Effect.draw 1, Effect.gainLife 3, Effect.scry 1]
        chooseAtResolution := true })) #[]

#guard
  match spellOrAsked.pending with
  | .resolutionChoice p (.chooseOption (.mode ..)) =>
    p == ⟨0⟩ && spellOrAsked.topInterp?.isSome
  | _ => false

def spellOrDrew : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 0)

#guard
  (spellOrDrew.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (spellOrDrew.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    spellOrDrew.topInterp?.isNone

def spellOrGained : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 1)

#guard
  (spellOrGained.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    (spellOrGained.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size

def spellOrScried : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 2)

#guard
  match spellOrScried.pending with
  | .scry p 1 _ => p == ⟨0⟩ && spellOrScried.topInterp?.isNone
  | _ => false

#guard
  let before := (afterDraw.player ⟨0⟩).hand.size
  let g := afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.chooseModes { modes := #[Effect.draw 1], chooseAtResolution := true })) #[]
  (g.player ⟨0⟩).hand.size == before + 1 && g.pending == .none && g.topInterp?.isNone

#guard uneasyPartings.spellEffect == some Effect.putOnTopOrBottom

/-- Putting counters on `.allTargets` puts the requested kind on each creature target.
+1/+1 still uses the counter triggers. -/
def countersOnTargets (kind : CounterKind) (n : Nat) : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩
    { targets := TargetSpec.creature.asUpTo 2
      body := Instruction.putCounters .allTargets kind (.const (Int.ofNat n)) }
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  let g := countersOnTargets .stun 2
  (namedPermanent g "Grizzly Bears").status.stun == 2 &&
    (namedPermanent g "Rumbling Baloth").status.stun == 2 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 0 &&
    !g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id

#guard
  let g := countersOnTargets .flying 1
  (namedPermanent g "Grizzly Bears").status.counters.count .flying == 1 &&
    (namedPermanent g "Rumbling Baloth").status.counters.count .flying == 1

#guard
  let g := countersOnTargets .firstStrike 1
  (namedPermanent g "Grizzly Bears").status.counters.count .firstStrike == 1

#guard
  let g := countersOnTargets .shield 3
  (namedPermanent g "Grizzly Bears").status.shield == 3 &&
    (namedPermanent g "Rumbling Baloth").status.shield == 3

def plusOneCreatureAndLife : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ (Effect.plusOneUpToOneAndPlayerGainsLife 2)
    #[Target.permanent bears.id, Target.player ⟨0⟩]

#guard
  (namedPermanent plusOneCreatureAndLife "Grizzly Bears").status.plusOnePlusOne == 1 &&
    plusOneCreatureAndLife.gotPlusOneThisTurn (namedPermanent plusOneCreatureAndLife "Grizzly Bears").id &&
    plusOneCreatureAndLife.loggedLifeGained ⟨0⟩ == 2

#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.applyEffect ⟨0⟩
    (Effect.plusOneUpToOneAndPlayerGainsLife 1 .minusOneMinusOne)
    #[Target.player ⟨0⟩]
  (namedPermanent g "Grizzly Bears").status.minusOneMinusOne == 0 &&
    g.loggedLifeGained ⟨0⟩ == 1

/-- `.target 0` puts counters only on the first slot (creature you control).
A later opposing creature is left alone. +1/+1 still uses the counter triggers. -/
def countersOnFirstYouControl : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControlThenOppCreature
      (Instruction.putCounters (.target 0) .plusOnePlusOne (.const 2)))
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  (namedPermanent countersOnFirstYouControl "Grizzly Bears").status.plusOnePlusOne == 2 &&
    countersOnFirstYouControl.gotPlusOneThisTurn (namedPermanent countersOnFirstYouControl "Grizzly Bears").id &&
    (namedPermanent countersOnFirstYouControl "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let g := g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControlThenOppCreature
      (Instruction.putCounters (.target 0) .stun (.const 2)))
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent g "Grizzly Bears").status.stun == 2 &&
    (namedPermanent g "Rumbling Baloth").status.stun == 0

/- A first target you do not control is illegal for `.creatureYouControl`. -/
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.putCounters (.target 0) .stun (.const 1)))
    #[Target.permanent bears.id]
  (namedPermanent g "Grizzly Bears").status.stun == 0

/-- Plus-one-then-fight puts the counters, then the two creatures fight.
Counters still land when the opposing creature is already gone. -/
def plusOneThenFightResolved : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  (namedPermanent plusOneThenFightResolved "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent plusOneThenFightResolved "Grizzly Bears").status.damage == 4 &&
    (namedPermanent plusOneThenFightResolved "Rumbling Baloth").status.damage == 4 &&
    (namedPermanent plusOneThenFightResolved "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let (g, _) := g.move baloth.id (.graveyard ⟨1⟩) none
  let g := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent g "Grizzly Bears").status.damage == 0

/- Hexproof on the opposing creature makes that fight target illegal.
The counters still land. The same check is `Effect.fight`. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let g := g.createEffect (.keywordsUntilEot baloth.id #[Keyword.hexproof])
  let fought := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]
  let alone := g.applyEffect ⟨0⟩ Effect.fight
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent fought "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent fought "Grizzly Bears").status.damage == 0 &&
    (namedPermanent fought "Rumbling Baloth").status.damage == 0 &&
    (namedPermanent alone "Grizzly Bears").status.damage == 0 &&
    (namedPermanent alone "Rumbling Baloth").status.damage == 0

/-- From hand, only the targeted creature gets a counter. From a graveyard,
each other creature you control gets one too, and the target is not counted twice.
An opponent's creature is left alone. -/
def momentBoard : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  addPermanent g rumblingBaloth ⟨1⟩ ⟨1⟩

def momentFromHand : Game :=
  let bears := namedPermanent momentBoard "Grizzly Bears"
  momentBoard.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := false)

def momentFromGraveyard : Game :=
  let bears := namedPermanent momentBoard "Grizzly Bears"
  momentBoard.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := true)

#guard
  (namedPermanent momentFromHand "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromHand "Hill Giant").status.plusOnePlusOne == 0 &&
    (namedPermanent momentFromHand "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  (namedPermanent momentFromGraveyard "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromGraveyard "Hill Giant").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromGraveyard "Rumbling Baloth").status.plusOnePlusOne == 0 &&
    momentFromGraveyard.gotPlusOneThisTurn (namedPermanent momentFromGraveyard "Grizzly Bears").id &&
    momentFromGraveyard.gotPlusOneThisTurn (namedPermanent momentFromGraveyard "Hill Giant").id

/- An illegal target resolves none of the sequence, including the graveyard follow-up. -/
#guard
  let g := momentBoard
  let bears := namedPermanent g "Grizzly Bears"
  let (g, moved) := g.move bears.id (.graveyard ⟨0⟩) none
  let g := g.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := true)
  (namedPermanent g "Hill Giant").status.plusOnePlusOne == 0 &&
    (g.object! moved).status.plusOnePlusOne == 0

/-- `.loseLife` sends the loss to the named recipient. The controller is
untouched when an opponent, a targeted player, or a permanent's controller
loses the life. -/
def opponentsLoseTwo : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.eachOpponentLosesLife 2) #[]

#guard
  (opponentsLoseTwo.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (opponentsLoseTwo.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 2

def targetPlayerLosesThree : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .player (Instruction.loseLifeFixed 3 (.target 0)))
    #[Target.player ⟨1⟩]

#guard
  (targetPlayerLosesThree.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (targetPlayerLosesThree.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 3

def controllerOfBearLosesTwo : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ (Effect.destroyTargetCreatureControllerLosesLife 2)
    #[Target.permanent bears.id]

#guard
  (controllerOfBearLosesTwo.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (controllerOfBearLosesTwo.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 2 &&
    !controllerOfBearLosesTwo.battlefield.any (fun o => o.name == "Grizzly Bears")

/-- `.millThenPut` puts the named slice of the milled cards into hand.
`oneOf` asks for one instant or sorcery, `upTo` may take lands, and `allOf`
moves every instant or sorcery without a choice. -/
def millLibrary : Game :=
  emptyHand (emptyLibrary afterDraw ⟨0⟩) ⟨0⟩

def millOneInstantOrSorcery : Game :=
  let g := addToLibraryTop (addToLibraryTop millLibrary mountain ⟨0⟩) lightningBolt ⟨0⟩
  (addToLibraryTop g shock ⟨0⟩).applyEffect ⟨0⟩ (Effect.millThenPutInstantOrSorcery 3) #[]

#guard
  match millOneInstantOrSorcery.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 .., action := .toHand, .. }) => ids.size == 2
  | _ => false

def millUpToTwoLands : Game :=
  let g := addToLibraryTop (addToLibraryTop millLibrary shock ⟨0⟩) forest ⟨0⟩
  (addToLibraryTop g mountain ⟨0⟩).applyEffect ⟨0⟩ (Effect.millThenPutLands 3 2) #[]

#guard
  match millUpToTwoLands.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 0 2 .., action := .toHand, .. }) => ids.size == 2
  | _ => false

def millAllInstants : Game :=
  (addToLibraryTop (addToLibraryTop millLibrary mountain ⟨0⟩) lightningBolt ⟨0⟩).applyEffect
    ⟨0⟩ (Effect.millThenPutAllInstantsOrSorceries 2) #[]

#guard
  let hand := (millAllInstants.player ⟨0⟩).hand
  let gy := (millAllInstants.player ⟨0⟩).graveyard
  hand.any (fun id => (millAllInstants.object! id).name == "Lightning Bolt") &&
    gy.any (fun id => (millAllInstants.object! id).name == "Mountain") &&
    !hand.any (fun id => (millAllInstants.object! id).name == "Mountain")

/-- `.spellsCostLessThisTurn` records the named characteristic. A card-type
discount does not also discount a supertype, and the reverse. -/
def artifactsCostOneLess : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.artifactSpellsCostLessThisTurn 1) #[]

#guard
  artifactsCostOneLess.typeSpellCostLessThisTurn ⟨0⟩ == #[(.artifact, 1)] &&
    (artifactsCostOneLess.supertypeSpellCostLessThisTurn ⟨0⟩).isEmpty &&
    (artifactsCostOneLess.typeSpellCostLessThisTurn ⟨1⟩).isEmpty

def legendariesCostTwoLess : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.supertypeSpellsCostLessThisTurn 2) #[]

#guard
  legendariesCostTwoLess.supertypeSpellCostLessThisTurn ⟨0⟩ ==
      #[(.legendary, 2)] &&
    (legendariesCostTwoLess.typeSpellCostLessThisTurn ⟨0⟩).isEmpty &&
    (legendariesCostTwoLess.supertypeSpellCostLessThisTurn ⟨1⟩).isEmpty

/-- `.dealDamageToEachCreature` damages the named set. The controller's Bear
is spared when only opposing creatures are damaged, and the Goblin is spared
when the damage skips that subtype. -/
def bearAndGoblin : Game :=
  addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩

def oppCreaturesTakeTwo : Game :=
  bearAndGoblin.applyEffect ⟨0⟩ (Effect.dealDamageToEachOppCreature 2) #[]

#guard
  (namedPermanent oppCreaturesTakeTwo "Grizzly Bears").status.damage == 0 &&
    (namedPermanent oppCreaturesTakeTwo "Raging Goblin").status.damage == 2

def eachCreatureTakesOne : Game :=
  bearAndGoblin.applyEffect ⟨0⟩ (Effect.dealDamageToEachCreature 1) #[]

#guard
  (namedPermanent eachCreatureTakesOne "Grizzly Bears").status.damage == 1 &&
    (namedPermanent eachCreatureTakesOne "Raging Goblin").status.damage == 1

def nonGoblinsTakeThree : Game :=
  bearAndGoblin.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.damage (.deal .this (.objects (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .goblin))]))) (.const 3) {}))) #[]

#guard
  (namedPermanent nonGoblinsTakeThree "Grizzly Bears").status.damage == 3 &&
    (namedPermanent nonGoblinsTakeThree "Raging Goblin").status.damage == 0

/-- `.draw` sends the cards to the named recipient. The controller's hand is
untouched when the targeted player draws. -/
def targetPlayerDrawsTwo : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.targetPlayerDraw 2) #[Target.player ⟨1⟩]

#guard
  (targetPlayerDrawsTwo.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (targetPlayerDrawsTwo.player ⟨1⟩).hand.size == (afterDraw.player ⟨1⟩).hand.size + 2

/-- A token put into a graveyard ceases to exist, and that graveyard keeps
neither the token nor its id (CR 111.7 / 704.5d). A card already there stays. -/
def tokenInGraveyardCeases : Game :=
  let g := addToGraveyard afterDraw lightningBolt ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id (.graveyard ⟨0⟩) none
  g.checkSBA

#guard
  let before :=
    let g := addToGraveyard afterDraw lightningBolt ⟨0⟩
    let (g, tok) := g.createToken ⟨0⟩ Game.humanSoldierToken
    g.move tok.id (.graveyard ⟨0⟩) none
  let (_, movedId) := before
  let g := before.1
  (g.findObject? movedId).any (·.printed.isToken) &&
    (g.player ⟨0⟩).graveyard.contains movedId &&
    (g.player ⟨0⟩).graveyard.size == 2
#guard
  let g := tokenInGraveyardCeases
  let gy := (g.player ⟨0⟩).graveyard
  gy.size == 1 &&
    (g.object! gy[0]!).name == "Lightning Bolt" &&
    !gy.any (fun id => (g.findObject? id).isNone) &&
    !g.objects.any (·.printed.isToken) &&
    g.log.any (fun s => mentions s "ceases to exist")

/-- A token returned to hand ceases there, and the hand keeps no leftover id
(CR 704.5d). -/
def tokenInHandCeases : Game :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id (.hand ⟨0⟩) none
  g.checkSBA

#guard
  let g := tokenInHandCeases
  (g.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (g.player ⟨0⟩).hand.all (fun id => (g.findObject? id).isSome) &&
    !g.objects.any (·.printed.isToken)

/-- `.createTokens` gives the tokens to the named recipient. The controller
gets none when the targeted player creates them. -/
def targetPlayerCreatesLeviathan : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.targetPlayerCreatesTokens .leviathan65hexproof 1)
    #[Target.player ⟨1⟩]

#guard
  let leviathans :=
    targetPlayerCreatesLeviathan.battlefield.filter (fun o => o.name == "Leviathan")
  leviathans.size == 1 &&
    targetPlayerCreatesLeviathan.controlledBy (leviathans[0]!) ⟨1⟩ &&
    !targetPlayerCreatesLeviathan.controlledBy (leviathans[0]!) ⟨0⟩

/- CR 111.2 / 603.6a / 701.7a: when player 0 creates a creature token that enters
under player 1's control, `TriggerPattern.createTokens .you (.hasType .creature)` matches player 0 while
`TriggerPattern.creatureYouControlEnters` matches player 1. -/
#guard
  let creatorWatcher : CardDef := {
    name := "Creator Watcher", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern (.createTokens .you (.hasType .creature))
      (Instruction.drawFixed 1)
      (grouping := .oncePerBatch)]
  }
  let enterWatcher : CardDef := {
    name := "Enter Watcher", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .creatureYouControlEnters (Effect.triggerGainLife 1)]
  }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent afterDraw creatorWatcher ⟨0⟩ ⟨0⟩)
          creatorWatcher ⟨1⟩ ⟨1⟩)
        enterWatcher ⟨0⟩ ⟨0⟩)
      enterWatcher ⟨1⟩ ⟨1⟩
  let tokDef := Game.humanSoldierToken
  let tokSnap : EventObject := {
    id := some ⟨g0.nextObjectId⟩
    name := tokDef.name
    owner := ⟨1⟩
    controller := some ⟨1⟩
    zone := .battlefield
    types := tokDef.types
    subtypes := #[.human, .soldier]
    power := tokDef.powerValue
    toughness := tokDef.toughnessValue
    token := true
    printed := some tokDef
  }
  let g1 := g0.record (GameEvent.created g0.turnNumber ⟨0⟩ tokSnap
    (cause := .oneShotEffect (some ⟨999⟩) none (some ⟨0⟩)))
  g1.waitingTriggers.size == 2 &&
    g1.waitingTriggers.any (fun wt => wt.controller == ⟨0⟩ && wt.source.name == "Creator Watcher") &&
    g1.waitingTriggers.any (fun wt => wt.controller == ⟨1⟩ && wt.source.name == "Enter Watcher")

end Mtg.Engine.Tests
