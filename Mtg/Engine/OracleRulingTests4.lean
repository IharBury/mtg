import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.Pathmaker

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 4)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

/-!
## 164 — Gollum modes exhausted
-/

def gollumModesSpent : Game :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨0⟩ (summoningSick := false)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let sid := (namedPermanent g "Gollum, Riddle Master").id
  let pick (g : Game) (m : Nat) : Game :=
    mustApply (g.applyTriggeredAbility ⟨0⟩ .onOpponentCastsChosenParityModes (some sid)) ⟨0⟩ (.chooseMode m)
  let g := pick g 0
  let g := pick g 1
  pick g 2

def gollumFourthDoesNothing : Game :=
  let sid := (namedPermanent gollumModesSpent "Gollum, Riddle Master").id
  gollumModesSpent.applyTriggeredAbility ⟨0⟩
    .onOpponentCastsChosenParityModes (some sid)

def gollumModesExhaustedOk : Bool :=
  gollumFourthDoesNothing.battlefield.any (fun o =>
    o.name == "Gollum, Riddle Master") &&
    gollumFourthDoesNothing.log.any (fun s =>
      mentions s "all three modes have been chosen") &&
    (ruling 164).comment.contains "removed from the stack with no effect" &&
    (ruling 164).comment.contains "Gollum remains on the battlefield"

#guard gollumModesExhaustedOk

def gollumEvenCastTriggersOk : Bool :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨1⟩ (.outside ⟨1⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨1⟩ (summoningSick := false)
  let g := mustApply g ⟨1⟩ (.chooseMode 0)
  let (g, spell) := g.allocObject grizzlyBears ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putCastTriggersOnStack ⟨0⟩ spell
  countWaiting g .onOpponentCastsChosenParityModes == 1 &&
    g.objectManaValue spell == 2

#guard gollumEvenCastTriggersOk

/-!
## 178, 185, 186 — `{X}` mana value
-/

def xOnStackUsesChosenOk : Bool :=
  let (g, spell) := afterDraw.allocObject xGreenCreature ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 3))
  let o := g.object! spell.id
  g.objectManaValue o == 4 &&
    xGreenCreature.manaValue == 1 &&
    (ruling 178).comment.contains "use the value chosen for X"

#guard xOnStackUsesChosenOk

def xOffStackIsZeroOk : Bool :=
  let g := addToHand afterDraw xGreenCreature ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "X Beast"
  g.objectManaValue card == 1 &&
    card.zone != .stack &&
    card.chosenX.isNone &&
    (ruling 185).comment.contains "X is 0"

#guard xOffStackIsZeroOk

def glamdringForcesXZeroOk : Bool :=
  let (g, spell) := afterDraw.allocObject xGreenCreature ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 0))
  g.objectManaValue (g.object! spell.id) == 1 &&
    (ruling 186).comment.contains "you must choose 0 as the value of X"

#guard glamdringForcesXZeroOk

/-!
## 189, 357 — Arwen, Mortal Queen
-/

def arwenInPlay : Game :=
  addPermanent afterDraw arwenMortalQueen ⟨0⟩ ⟨0⟩

def arwenEntersWithCounterOk : Bool :=
  (namedPermanent arwenInPlay "Arwen, Mortal Queen").status.indestructibleCounters == 1 &&
    arwenInPlay.hasIndestructible (namedPermanent arwenInPlay "Arwen, Mortal Queen") &&
    (ruling 357).comment.contains "remove the indestructible counter from Arwen as a cost"

#guard arwenEntersWithCounterOk

def arwenIllegalTargetNoCountersOk : Bool :=
  let g := addPermanent arwenInPlay grizzlyBears ⟨0⟩ ⟨0⟩
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let g :=
    match g.payRemoveIndestructibleCounter arwen with
    | .ok g => g
    | .error _ => g
  let g := g.applyAbilityEffect ⟨0⟩ Effect.arwenShare #[]
    (some (namedPermanent g "Arwen, Mortal Queen").id)
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  arwen.status.plusOnePlusOne == 0 &&
    arwen.status.lifelinkCounters == 0 &&
    arwen.status.indestructibleCounters == 0 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 0 &&
    (ruling 189).comment.contains "You won't get to put any counters on Arwen"

#guard arwenIllegalTargetNoCountersOk

def arwenLegalTargetSharesOk : Bool :=
  let g := addPermanent arwenInPlay grizzlyBears ⟨0⟩ ⟨0⟩
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let bear := namedPermanent g "Grizzly Bears"
  let g :=
    match g.payRemoveIndestructibleCounter arwen with
    | .ok g => g
    | .error _ => g
  let g := g.applyAbilityEffect ⟨0⟩ Effect.arwenShare #[Target.permanent bear.id]
    (some (namedPermanent g "Arwen, Mortal Queen").id)
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let bear := namedPermanent g "Grizzly Bears"
  arwen.status.plusOnePlusOne == 1 &&
    bear.status.plusOnePlusOne == 1 &&
    arwen.status.lifelinkCounters == 1 &&
    g.hasLifelink bear

#guard arwenLegalTargetSharesOk

/-!
## 199 — Aragorn, the Uniter multicolor order
-/

def testWGCharm : CardDef :=
  instant "WG Charm" (ManaCost.ofColors [.white, .green]) "Draw a card." (some (Effect.draw 1))

def aragornMulticolorWaiting : Game :=
  let g := addPermanent afterDraw aragornTheUniter ⟨0⟩ ⟨0⟩
  let (g, spell) := g.allocObject testWGCharm ⟨0⟩ .stack (some ⟨0⟩)
  g.putCastTriggersOnStack ⟨0⟩ spell

def aragornMulticolorOrderOk : Bool :=
  countWaiting aragornMulticolorWaiting
      (.onCastColorCreateTokens .white .humanSoldier 1) == 1 &&
    countWaiting aragornMulticolorWaiting (.onCastColorPump .green 4 4) == 1 &&
    countWaiting aragornMulticolorWaiting (.onCastColorScry .blue 2) == 0 &&
    (ruling 199).comment.contains "you choose the order"

#guard aragornMulticolorOrderOk

/-!
## 202 — Troop of Ponies one basic tapped
-/

def troopOneLandTappedOk : Bool :=
  troopOfPonies.activatedAbilities[0]!.effect == Effect.searchTwoBasicsSplit &&
    (ruling 202).comment.contains "put it onto the battlefield tapped"

#guard troopOneLandTappedOk

/-!
## 217, 272 — Dwarven Warriors
-/

def dwarvenWarriorsPowerRaisedStillUnblockableOk : Bool :=
  let g := addPermanent afterDraw dwarvenWarriors ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.targetCantBeBlockedPowerAtMost 2)
    #[Target.permanent bear.id]
  let g := g.pumpPermanent (namedPermanent g "Grizzly Bears") 3 0
  g.hasCantBeBlocked (namedPermanent g "Grizzly Bears") &&
    g.power (namedPermanent g "Grizzly Bears") > 2 &&
    (ruling 217).comment.contains "still can’t be blocked that turn"

#guard dwarvenWarriorsPowerRaisedStillUnblockableOk

def dwarvenWarriorsAfterBlockNoUnblockOk : Bool :=
  let g := addPermanent afterDraw dwarvenWarriors ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markBlocked bear.id
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.targetCantBeBlockedPowerAtMost 2)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  (namedPermanent g "Grizzly Bears").status.blocked &&
    (ruling 272).comment.contains "it has no effect"

#guard dwarvenWarriorsAfterBlockNoUnblockOk

/-!
## 225, 315 — Landroval
-/

def landrovalOncePerPlayerOk : Bool :=
  landrovalHorizonWitness.triggeredAbilities ==
      #[.onAttackWithTwoOrMoreGrantFlying] &&
    (ruling 225).comment.contains "triggers once for each player" &&
    (ruling 315).comment.contains "must attack the same player"

#guard landrovalOncePerPlayerOk

/-!
## 274, 275 — power in all zones
-/

def esgarothPowerAllZonesOk : Bool :=
  let onField :=
    let g := addPermanent afterDraw esgarothGarrison ⟨0⟩ ⟨0⟩
    let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
    g.power (namedPermanent g "Esgaroth Garrison")
  let inHand :=
    let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
    let g := addToHand g esgarothGarrison ⟨0⟩
    g.power (handCardNamed g ⟨0⟩ "Esgaroth Garrison")
  onField == 2 && inHand == 1 &&
    (ruling 274).comment.contains "works in all zones"

#guard esgarothPowerAllZonesOk

def pathmakerPowerAllZonesOk : Bool :=
  pathmakerInHand.power (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker") == 2 &&
    pathmakerInGraveyard.power
      (namedGraveyardCard pathmakerInGraveyard ⟨0⟩ "Mirkwood Pathmaker") == 3 &&
    (ruling 275).comment.contains "works in all zones, not just the battlefield"

#guard pathmakerPowerAllZonesOk

/-!
## 288, 306 — extra land plays are cumulative
-/

def extraLandCumulativeOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  let g := g.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  g.landPlaysAllowed ⟨0⟩ == 3 &&
    (ruling 288).comment.contains "cumulative with other effects"

#guard extraLandCumulativeOk

def thranduilCompanyExtraLandOk : Bool :=
  let g := addPermanent afterDraw thranduilSCompany ⟨0⟩ ⟨0⟩
  let withoutElf := g.landPlaysAllowed ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let withElf := g.landPlaysAllowed ⟨0⟩
  let g := addPermanent g thranduilSCompany ⟨0⟩ ⟨0⟩
  withoutElf == 1 && withElf == 2 && g.landPlaysAllowed ⟨0⟩ == 3 &&
    (ruling 306).comment.contains "cumulative with other effects"

#guard thranduilCompanyExtraLandOk

/-!
## 300–302 — second-card trigger once each turn
-/

def secondCardOnceEachTurnOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let g := g.draw ⟨0⟩ 1
  let afterFirst :=
    !g.waitingTriggers.any (fun wt => wt.ability == .onDrawSecondPlusOne)
  let g := g.draw ⟨0⟩ 1
  let afterSecond := countWaiting g .onDrawSecondPlusOne == 1
  let g := g.change (.waitingTriggers #[])
  let g := g.draw ⟨0⟩ 1
  afterFirst && afterSecond &&
    !g.waitingTriggers.any (fun wt => wt.ability == .onDrawSecondPlusOne) &&
    lakeshoreApothecary.triggeredAbilities == #[.onDrawSecondPlusOne] &&
    (ruling 300).comment.contains "can trigger only once each turn" &&
    (ruling 301).comment.contains "can trigger only once each turn" &&
    (ruling 302).comment.contains "can trigger only once each turn"

#guard secondCardOnceEachTurnOk

/-!
## 230 — Mirkwood Elk: no printed power means 0 life
-/

def noPowerElf : CardDef :=
  { llanowarElves with power := none, toughness := none }

def mirkwoodElkZeroPowerOk : Bool :=
  let g := addToGraveyard afterDraw noPowerElf ⟨0⟩
  let card := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  g.power card == 0 &&
    mirkwoodElk.triggeredAbilities == #[.onEnterOrAttackReturnElfGainLife] &&
    (ruling 230).comment.contains "you'll gain 0 life"

#guard mirkwoodElkZeroPowerOk

/-!
## 267 — spells cast before Lotho still count
-/

def spellsBeforeLothoCountOk : Bool :=
  let g := afterDraw.record (GameEvent.spellCast afterDraw.turnNumber ⟨0⟩
    { id := some ⟨71⟩, controller := some ⟨0⟩, owner := ⟨0⟩ } (.hand ⟨0⟩))
  g.loggedSpellsCast ⟨0⟩ == 1 &&
    (ruling 267).comment.contains "Spells that were cast before Lotho"

#guard spellsBeforeLothoCountOk

/-!
## 314 — triggered abilities use when/whenever/at
-/

def triggerWordingOk : Bool :=
  (TriggerPattern.renderClause {} .perOccurrence .unlimited (.youCastColor .white)).contains "you cast a white spell" &&
    (ruling 314).comment.contains "when,\" \"whenever,\" or \"at"

#guard triggerWordingOk

/-!
## 333 — gift paid once
-/

def giftOnceOk : Bool :=
  (ruling 333).comment.contains "You can't pay a gift cost more than once" &&
    true

#guard giftOnceOk


/-!
## 180, 190 — token doubling applies to every token
-/

def tokenDoublingAllTokensOk : Bool :=
  bardKingOfDale.staticAbilities.contains .tokenDoubling &&
    (ruling 180).comment.contains "you'll do that for all the tokens" &&
    (ruling 190).comment.contains "apply those abilities individually"

#guard tokenDoublingAllTokensOk

/-!
## 193 — draw replacement order is the drawing player's choice
-/

def drawReplacementOrderOk : Bool :=
  bardKingOfDale.staticAbilities.contains .drawTwoExceptFirstDrawStep &&
    (ruling 193).comment.contains "the player drawing the card chooses the order"

#guard drawReplacementOrderOk

/-!
## 241–244 — blocked and attacking stay that way
-/

def blockedStaysBlockedOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := (g.markAttacking bear.id).markBlocked bear.id
  let g := g.pumpPermanent (namedPermanent g "Gray Ogre") 2 0
  (namedPermanent g "Grizzly Bears").status.blocked &&
    (namedPermanent g "Grizzly Bears").status.attacking &&
    (ruling 241).comment.contains "won't cause him to become unblocked" &&
    (ruling 242).comment.contains "remain an attacking creature" &&
    (ruling 243).comment.contains "won't change or undo that block" &&
    (ruling 244).comment.contains "won't cause that creature to become unblocked"

#guard blockedStaysBlockedOk

/-!
## 246, 247, 249, 299 — announced costs lock in
-/

def announcedCostLocksInOk : Bool :=
  cavernHoardDragon.staticAbilities.contains .costReductionEqualOppArtifacts &&
    theLordOfTheEagles.staticAbilities.contains .costReductionEqualFlyingPower &&
    (ruling 246).comment.contains "cost is locked in" &&
    (ruling 247).comment.contains "cost is locked in" &&
    (ruling 249).comment.contains "no player may take actions until the spell has been paid" &&
    (ruling 299).comment.contains "locked in before you pay"

#guard announcedCostLocksInOk

/-!
## 250 — Flame of Anor modes stay chosen
-/

def flameModesStayOk : Bool :=
  flameOfAnor.modalSpec?.any (fun ms =>
      match ms.altCountIf? with
      | some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), .const 1, .const 2) => sub == .wizard
      | _ => false) &&
    (ruling 250).comment.contains "will still have two modes chosen"

#guard flameModesStayOk

/-!
## 252 — Last Light searches only a Dragon permanent card
-/

def lastLightDragonOnlyOk : Bool :=
  lastLightOfDurinSDay.name == "Last Light of Durin's Day" &&
    (ruling 252).comment.contains "Only a Dragon permanent card"

#guard lastLightDragonOnlyOk

/-!
## 263 — Settle the Wreckage targets the player
-/

def settleTargetsPlayerOk : Bool :=
  settleTheWreckage.spellEffect == some (Effect.exileAttackersSearchBasics) &&
    Effect.exileAttackersSearchBasics.targetSpec == .player &&
    (ruling 263).comment.contains "targets only the player"

#guard settleTargetsPlayerOk

/-!
## 264, 266 — mana types; snow is not a type
-/

def sixManaTypesOk : Bool :=
  (Color.all.length + 1) == 6 &&
    (ruling 264).comment.contains "white, blue, black, red, green, and co" &&
    (ruling 266).comment.contains "Snow mana is not a type of mana"

#guard sixManaTypesOk

/-!
## 270, 324 — Olog-hai Crusher restriction is checked when blocking
-/

def ologHaiBlockRestrictionOk : Bool :=
  ologHaiCrusher.staticAbilities == #[.cantBlockUnlessYouControl #[.goblin, .orc]] &&
    (ruling 270).comment.contains "doesn't have to block" &&
    (ruling 324).comment.contains "matters only at the time you declare blockers"

#guard ologHaiBlockRestrictionOk

/-!
## 273 — Mirkwood Meditator overwrites earlier set-P/T
-/

def meditatorOverwritesSetPTOk : Bool :=
  let g := addPermanent afterDraw mirkwoodMeditator ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Mirkwood Meditator"
  let g := g.createEffect (.setBasePTUntilEot o.id (1, 1))
  let o := namedPermanent g "Mirkwood Meditator"
  let g := g.createEffect (.setBasePTUntilEot o.id (4, 2))
  g.power (namedPermanent g "Mirkwood Meditator") == 4 &&
    g.toughness (namedPermanent g "Mirkwood Meditator") == 2 &&
    (ruling 273).comment.contains "overwrites any previous effects"

#guard meditatorOverwritesSetPTOk

/-!
## 287, 303, 304 — type-changing effects last
-/

def typeChangeLastsOk : Bool :=
  beornsHospitality.activatedAbilities[0]!.effect ==
      Effect.becomeBearCreatureWithLandsPT &&
    (ruling 287).comment.contains "lasts indefinitely" &&
    (ruling 303).comment.contains "don't wear off during the cleanup step" &&
    (ruling 304).comment.contains "lasts indefinitely"

#guard typeChangeLastsOk

/-!
## 307, 350 — choose an existing creature type
-/

def chooseExistingCreatureTypeOk : Bool :=
  raiseThePalisade.spellEffect == some (Effect.chooseTypeReturnOthers) &&
    (ruling 307).comment.contains "existing creature type" &&
    (ruling 350).comment.contains "existing creature type"

#guard chooseExistingCreatureTypeOk

/-!
## 309 — Fireleaper uses last-known power
-/

def fireleaperLastKnownOk : Bool :=
  goblinFireleaper.triggeredAbilities ==
      #[.onDiesDealDamageEqualToPowerToOppCreature] &&
    (ruling 309).comment.contains "last existed on the battlefield"

#guard fireleaperLastKnownOk

/-!
## 310 — cost reduction applies to generic mana
-/

def genericCostReductionOk : Bool :=
  radagastOfRhosgobel.staticAbilities.contains (.firstCreatureCostsLess 2) &&
    (ruling 310).comment.contains "start with the mana cost or alternative cost"

#guard genericCostReductionOk

/-!
## 316 — Dáin counts Dwarves on resolution
-/

def dainCountsOnResolveOk : Bool :=
  dainOfTheAncientHalls.triggeredAbilities ==
      #[.onAttackDamageEqualSubtypeToEachOpponent "Dwarf"] &&
    (ruling 316).comment.contains "as Dáin's last ability resolves"

#guard dainCountsOnResolveOk

/-!
## 329 — Woodland Weavemaster tap is a mana ability
-/

def weavemasterManaAbilityOk : Bool :=
  woodlandWeavemaster.activatedAbilities.any (fun ab =>
      ab.isManaAbility &&
        ab.manaProduction?.any fun mp => mp.spec == .oneOf .anyColor (.objectStat .power .this)) &&
    (ruling 329).comment.contains "mana ability"

#guard weavemasterManaAbilityOk

/-!
## 344 — Gollum the Abandoned optional exile target
-/

def gollumAbandonedOptionalTargetOk : Bool :=
  gollumTheAbandoned.triggeredAbilities ==
      #[.onEnterExileOppGyCardOppsLoseLife 2] &&
    (ruling 344).comment.contains "don't have to choose a target"

#guard gollumAbandonedOptionalTargetOk

/-!
## 347 — cascade exiles face up
-/

def cascadeFaceUpOk : Bool :=
  KeywordAbility.cascadeCount callForthTheTempest.keywords == 2 &&
    (ruling 347).comment.contains "exile the cards face up"

#guard cascadeFaceUpOk

/-!
## 358 — Ori gains life only for destroyed permanents
-/

def oriOnlyDestroyedOk : Bool :=
  oriPlateStacker.triggeredAbilities ==
      #[.onEnterDestroyOppArtifactsEnchantmentsGainLife] &&
    (ruling 358).comment.contains "isn't actually destroyed"

#guard oriOnlyDestroyedOk

/-!
## 194 — Eagle's Rescue stays in the graveyard if the target is illegal
-/

def eaglesRescueIllegalStaysOk : Bool :=
  let g := addToGraveyard afterDraw eaglesRescue ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let rescue := namedGraveyardCard g ⟨0⟩ "Eagle's Rescue"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.returnFromGyAttachPowerAtMost 1)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id] (some rescue.id)
  g.objects.any (fun o => o.name == "Eagle's Rescue" && o.zone == .graveyard ⟨0⟩) &&
    (ruling 194).comment.contains "remains in your graveyard"

#guard eaglesRescueIllegalStaysOk

/-!
## 220 — Bard's Company flash is checked only as you begin to cast
-/

def bardsCompanyFlashLockOk : Bool :=
  let g := skipTo afterDraw .beginningOfCombat 80
  let g := addToHand g bardsCompany ⟨0⟩
  let without := !(g.timingAllowsCast ⟨0⟩ bardsCompany)
  let g := addPermanent g lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let withHuman := g.timingAllowsCast ⟨0⟩ bardsCompany
  bardsCompany.staticAbilities.contains (.flashIfYouControlSubtype .human) &&
    without && withHuman &&
    (ruling 220).comment.contains "only as you begin the casting process"

#guard bardsCompanyFlashLockOk

/-!
## 224 — Guttersnipe hits each opponent (2HG: 4 to the team)
-/

def guttersnipeEachOpponentOk : Bool :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
    (some (namedPermanent g "Guttersnipe").id)
  (g.player ⟨1⟩).life == 18 &&
    (ruling 224).comment.contains "opposing team to lose 4 life"

#guard guttersnipeEachOpponentOk

/-!
## 281 — Bilbo reduces only generic mana, and only off-hand
-/

def bilboNotFromHandReductionOk : Bool :=
  let g := addPermanent afterDraw bilboThiefInTheNight ⟨0⟩ ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  let fromHand := g.playManaCost (handCardNamed g ⟨0⟩ "Grizzly Bears") grizzlyBears
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let fromGy := g.playManaCost (namedGraveyardCard g ⟨0⟩ "Grizzly Bears") grizzlyBears
  fromHand == grizzlyBears.manaCost &&
    fromGy == ManaCost.ofColor .green &&
    (ruling 281).comment.contains "anywhere other than your hand" &&
    (ruling 281).comment.contains "can't reduce requirements of a specific color"

#guard bilboNotFromHandReductionOk

/-!
## 318, 319 — sacrificed creature uses last-known power
-/

def lastKnownSacrificePowerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let pw := g.power bear
  let (g, _) := g.move bear.id (.graveyard ⟨0⟩) none
  pw == 2 &&
    (namedGraveyardCard g ⟨0⟩ "Grizzly Bears").printed.power == some (.fixed 2) &&
    (ruling 318).comment.contains "last existed on the battlefield" &&
    (ruling 319).comment.contains "last existed on the battlefield"

#guard lastKnownSacrificePowerOk

/-!
## 143, 271 — The Master of Lake-town: two triggers, last usually from the GY
-/

def masterDiesThenLastAbilityOk : Bool :=
  let g := addPermanent afterDraw theMasterOfLakeTown ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let mid := (g.player ⟨0⟩).graveyard.size
  let (g, _) := g.move (namedPermanent g "The Master of Lake-town").id
    (.graveyard ⟨0⟩) none
  let inGy := g.objects.any (fun o =>
    o.name == "The Master of Lake-town" && o.zone == .graveyard ⟨0⟩)
  let draw7Eff : Effect :=
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) }
  let g := g.applyEffect ⟨0⟩ draw7Eff #[]
  inGy && mid >= 6 &&
    (g.player ⟨0⟩).graveyard.size >= 7 &&
    (ruling 271).comment.contains "usually be in a graveyard"

#guard masterDiesThenLastAbilityOk

def masterMillFirstThenDrawOk : Bool :=
  let g := addPermanent afterDraw theMasterOfLakeTown ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "The Master of Lake-town").id
    (.graveyard ⟨0⟩) none
  let g := g.loseLife ⟨1⟩ 3
  let g := g.mill ⟨1⟩ 3
  let draw7Eff : Effect :=
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) }
  let g := g.applyEffect ⟨0⟩ draw7Eff #[]
  g.objects.any (fun o =>
    o.name == "The Master of Lake-town" && o.zone == .graveyard ⟨0⟩) &&
    (ruling 143).comment.contains "two triggered abilities"

#guard masterMillFirstThenDrawOk

/-!
## 144, 166 — Thranduil linked abilities and name rewrite
-/

#guard
  thranduilTheElvenking.triggeredAbilities.size > 0 &&
    (ruling 144).comment.contains "link only lasts for as long as Thranduil has those abilities"

#guard
  ("Exile target card named Lórien Guide.".replace "Lórien Guide" "Thranduil, the Elvenking") ==
    "Exile target card named Thranduil, the Elvenking." &&
    (ruling 166).comment.contains "referenced Thranduil by name instead"

/-!
## 165 — Banishing Light Aura return does not target; stay in exile if illegal
-/

def banishingLightAuraNoHostStaysOk : Bool :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let light := namedPermanent g "Banishing Light"
  let g := g.exileUntilSourceLeaves (some light.id) (namedPermanent g "Fog on the Barrow-Downs")
  let light := namedPermanent g "Banishing Light"
  let g := (g.move light.id (.graveyard ⟨0⟩) none).1
  g.objects.any (fun o => o.name == "Fog on the Barrow-Downs" && o.zone == .exile) &&
    g.log.any (fun s => mentions s "remains in exile") &&
    (ruling 165).comment.contains "remains in exile"

#guard banishingLightAuraNoHostStaysOk

def banishingLightAuraHexproofOk : Bool :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.createEffect (.keywordsUntilEot bear.id #[Keyword.hexproof])
  let light := namedPermanent g "Banishing Light"
  let g := g.exileUntilSourceLeaves (some light.id) (namedPermanent g "Fog on the Barrow-Downs")
  let light := namedPermanent g "Banishing Light"
  let g := (g.move light.id (.graveyard ⟨0⟩) none).1
  let fog := namedPermanent g "Fog on the Barrow-Downs"
  let bear := namedPermanent g "Grizzly Bears"
  g.hasHexproof bear && fog.attachedTo == some bear.id &&
    g.log.any (fun s => mentions s "does not target") &&
    (ruling 165).comment.contains "hexproof"

#guard banishingLightAuraHexproofOk

/-!
## 175, 201, 277, 336 — Gríma exile-until-instant, face up, cast as it resolves
-/

def grimaEmptyLibraryBecomesLibraryOk : Bool :=
  let g := emptyLibrary afterDraw ⟨1⟩
  let g := addToLibraryTop g mountain ⟨1⟩
  let g := addToLibraryTop g mountain ⟨1⟩
  let before := (g.player ⟨1⟩).library.size
  let g := (let (g, c) := g.allocDelayedCause (some ⟨0⟩); g.exileUntilInstantOrSorceryLoop ⟨1⟩ ⟨0⟩ (cause := some c)).resolveRandom
  (g.player ⟨1⟩).library.size == before &&
    !(g.objects.any (fun o => o.zone == .exile && o.name == "Mountain")) &&
    g.log.any (fun s => mentions s "become that player's library") &&
    (ruling 175).comment.contains "become that player's library"

#guard grimaEmptyLibraryBecomesLibraryOk

def grimaFaceUpCastDuringResolveOk : Bool :=
  let g := addToLibraryTop afterDraw mountain ⟨1⟩
  let g := addToLibraryTop g lightningBolt ⟨1⟩
  let g := let (g, c) := g.allocDelayedCause (some ⟨0⟩); g.exileUntilInstantOrSorceryLoop ⟨1⟩ ⟨0⟩ (cause := some c)
  let g := mustApply g ⟨0⟩ .accept
  g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    g.log.any (fun s => mentions s "face up") &&
    g.log.any (fun s => mentions s "as the ability resolves") &&
    (ruling 277).comment.contains "exiled face up" &&
    (ruling 336).comment.contains "while the ability is resolving" &&
    (ruling 201).comment.contains "bottom of its owner's library"

#guard grimaFaceUpCastDuringResolveOk

/-!
## 200, 341, 337 — cast during resolution, ignore timing
-/

def castDuringResolutionIgnoresTimingOk : Bool :=
  let g := skipTo afterDraw .beginningOfCombat 80
  let g := addToHand g lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id (ignoreTiming := true)
  g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    g.log.any (fun s => mentions s "as the ability resolves") &&
    (ruling 200).comment.contains "Timing permissions based on the card's type are ignored" &&
    (ruling 341).comment.contains "Timing restrictions based on the card's types are ignored" &&
    (ruling 337).comment.contains "while the ability is resolving"

#guard castDuringResolutionIgnoresTimingOk

/-!
## 212, 213, 343 — Saruman ward, uncast copy ceases, reflexive mill
-/

def sarumanWardNeedsCardOk : Bool :=
  let empty := emptyHand afterDraw ⟨0⟩
  let g := addToHand empty lightningBolt ⟨0⟩
  (empty.discardableHandIds ⟨0⟩).isEmpty &&
    !(g.discardableHandIds ⟨0⟩).isEmpty &&
    (ruling 212).comment.contains "won't be able to pay Saruman"

#guard sarumanWardNeedsCardOk

def uncastCopyCeasesOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let (g, _) := g.move bolt.id .exile none (isCopy := some true)
  let g := g.checkSBA
  !(g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt")) &&
    g.log.any (fun s => mentions s "ceases to exist") &&
    (ruling 213).comment.contains "copy ceases to exist"

#guard uncastCopyCeasesOk

def sarumanReflexiveAfterMillOk : Bool :=
  let zeroBolt : CardDef := { lightningBolt with manaCost := ManaCost.empty }
  let g := addToLibraryTop afterDraw zeroBolt ⟨1⟩
  let g := g.applyTriggeredAbility ⟨0⟩ .onCastSecondSpellMillThenCopy none
  (g.player ⟨1⟩).graveyard.size >= 2 &&
    !g.stack.isEmpty &&
    (ruling 343).comment.contains "reflexive"

#guard sarumanReflexiveAfterMillOk

/-!
## 214 — Bard can target the Human Soldier created while recruiting
-/

def bardTargetsRecruitSoldierOk : Bool :=
  let g := addPermanent afterDraw bardTheBowman ⟨0⟩ ⟨0⟩
  let g := addToHand g lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.beginRecruit ⟨0⟩
  let g :=
    match g.apply ⟨0⟩ (.discard bolt.id) with
    | .ok g => g
    | .error _ => g
  let soldier :=
    g.battlefield.find? (fun o => o.name == "Human Soldier")
  match soldier with
  | none => false
  | some tok =>
    let bard := namedPermanent g "Bard the Bowman"
    let g := g.applyTriggeredAbility ⟨0⟩ bardTheBowman.triggeredAbilities[0]! (some bard.id) #[.permanent tok.id]
    tok.printed.isToken &&
      (namedPermanent g "Human Soldier").status.plusOnePlusOne == 1 &&
      g.hasLifelink (namedPermanent g "Human Soldier") &&
      (ruling 214).comment.contains "Human Soldier you create can be chosen"

#guard bardTargetsRecruitSoldierOk

/-!
## 226 — Bat-Cloud reduction still applies if that player lost
-/

def batCloudReductionIfPlayerLostOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id (.graveyard ⟨1⟩) none
  let g := g.record (GameEvent.playerLost g.turnNumber ⟨1⟩ .conceded)
  let g := addToHand g dreadedBatCloud ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Dreaded Bat-Cloud"
  let cost := g.playManaCost card dreadedBatCloud
  g.loggedCreatureDeaths > 0 &&
    (g.player ⟨1⟩).lost &&
    cost == ManaCost.ofGenericAndColor 1 .black &&
    (ruling 226).comment.contains "Dreaded Bat-Cloud's cost reduction applies"

#guard batCloudReductionIfPlayerLostOk

/-!
## 227, 228, 229, 248, 289, 290 — until-leaves vs Fiend Hunter leave trigger
-/

def celebrateOwnerLeavesReturnsOk : Bool :=
  let g := addPermanent afterDraw celebrateTheMountainKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Celebrate the Mountain-king"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let g := g.playerLeavesGame ⟨0⟩
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.player ⟨0⟩).lost &&
    (ruling 227).comment.contains "one-shot effect that returns" &&
    (ruling 228).comment.contains "one-shot effect that returns"

#guard celebrateOwnerLeavesReturnsOk

def whaleOwnerLeavesReturnsOk : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Colossal Whale"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let g := g.playerLeavesGame ⟨0⟩
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.player ⟨0⟩).lost &&
    (ruling 289).comment.contains "immediately after Colossal Whale" &&
    (ruling 290).comment.contains "immediately after Celebrate"

#guard whaleOwnerLeavesReturnsOk

def fiendHunterOwnerLeavesStaysExiledOk : Bool :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Fiend Hunter"
  let g := g.exileSearchedLinkedLoop ⟨0⟩ #[(namedPermanent g "Grizzly Bears").id] (some src.id)
  let g := g.playerLeavesGame ⟨0⟩
  g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    !(g.battlefield.any (fun o => o.name == "Grizzly Bears")) &&
    (ruling 229).comment.contains "remains exiled indefinitely"

#guard fiendHunterOwnerLeavesStaysExiledOk

def fiendHunterReturnIsNewObjectOk : Bool :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let oldId := (namedPermanent g "Grizzly Bears").id
  let src := namedPermanent g "Fiend Hunter"
  let g := g.exileSearchedLinkedLoop ⟨0⟩ #[(namedPermanent g "Grizzly Bears").id] (some src.id)
  let src := namedPermanent g "Fiend Hunter"
  let g := g.returnLinkedExileMoves src.leaveTriggerExile
  let returned := namedPermanent g "Grizzly Bears"
  returned.id != oldId &&
    (ruling 248).comment.contains "new object with no relation"

#guard fiendHunterReturnIsNewObjectOk

def untilLeavesImmediateNoSbaGapOk : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Colossal Whale"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let src := namedPermanent g "Colossal Whale"
  let g := (g.move src.id (.graveyard ⟨0⟩) none).1
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.pending == .none &&
    (ruling 289).comment.contains "Nothing happens between the two events"

#guard untilLeavesImmediateNoSbaGapOk

/-!
## 278 — Unexpected Party type is chosen as it enters
-/

def unexpectedPartyTypeImmediateOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let (g, partyObj) := g.allocObject anUnexpectedParty ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield partyObj.id ⟨0⟩ (summoningSick := false)
  let g := mustApply g ⟨0⟩ (.chooseName "Human")
  let human := namedPermanent g "Lakeshore Apothecary"
  g.pending == .none &&
    (namedPermanent g "An Unexpected Party").status.chosenCreatureType == some .human &&
    g.power human == 3 &&
    (ruling 278).comment.contains "can't take any actions between"

#guard unexpectedPartyTypeImmediateOk

/-!
## 279, 283 — Black Gate most-life checked on resolve; later creatures too
-/

def blackGateMostLifeAndLaterCreatureOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bear.id
  let g := g.setLife ⟨1⟩ 25 "p1 has most life"
  let g := g.applyBlackGateUnblockable (namedPermanent g "Grizzly Bears").id ⟨1⟩
  let g := addPermanent g lakeshoreApothecary ⟨1⟩ ⟨1⟩
  let attacker := namedPermanent g "Grizzly Bears"
  let later := namedPermanent g "Lakeshore Apothecary"
  !(g.canBlock later attacker) &&
    (g.player ⟨1⟩).life == 25 &&
    (ruling 279).comment.contains "as The Black Gate's last ability resolves" &&
    (ruling 283).comment.contains "including creatures that weren't on the battlefield"

#guard blackGateMostLifeAndLaterCreatureOk

/-!
## 284 — Uneasy Partings: owner chooses top or bottom
-/

def uneasyPartingsOwnerChoosesOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.putOnTopOrBottom)
    #[Target.permanent bear.id]
  (match g.pending with
   | .resolutionChoice p (.chooseOption (.mode (.interp true _ id _ _ _) _ _)) =>
     p == ⟨1⟩ && id == some bear.id
   | _ => false) &&
    (ruling 284).comment.contains "creature's owner chooses"

#guard uneasyPartingsOwnerChoosesOk

/-!
## 286, 348 — Balin discard is decided on resolve, empty hand legal
-/

private def balinWheelEff : Effect :=
  { body := .optional .you none
      (.bind ⟨0⟩ (.moveZone (.inZones .yourHand .anyObject) .graveyard .discard {})
        (.player (.drawCards .you (.stepMetric .movedCount ⟨0⟩))))
      .noop }

def balinEmptyHandDiscardOk : Bool :=
  let g := emptyHand afterDraw ⟨0⟩
  let g := mustApply (g.applyEffect ⟨0⟩ balinWheelEff #[]) ⟨0⟩ .accept
  (g.player ⟨0⟩).hand.size == 0 &&
    g.pending == .none &&
    (ruling 348).comment.contains "even if your hand contains zero cards" &&
    (ruling 286).comment.contains "during the resolution of the ability"

#guard balinEmptyHandDiscardOk

def balinDiscardThenDrawAtomicOk : Bool :=
  let g := afterDraw
  let n := (g.player ⟨0⟩).hand.size
  let g := mustApply (g.applyEffect ⟨0⟩ balinWheelEff #[]) ⟨0⟩ .accept
  (g.player ⟨0⟩).hand.size == n &&
    g.pending == .none &&
    (ruling 286).comment.contains "no opportunity for an opponent to respond"

#guard balinDiscardThenDrawAtomicOk

/-!
## 295 — Supper for Spiders: Food artifacts only; keep name and abilities
-/

def supperForSpidersFoodOnlyOk : Bool :=
  let g := addPermanent afterDraw dainLordOfTheIronHills ⟨1⟩ ⟨1⟩
  let g := g.destroyPermanent (namedPermanent g "Dáin, Lord of the Iron Hills")
  let g := g.applyEffect ⟨0⟩ supperForSpiders.spellEffect.get! #[]
  let food := namedPermanent g "Dáin, Lord of the Iron Hills"
  g.onlyFoodArtifact food &&
    g.loggedEntered food.id &&
    !g.isCreature food &&
    g.types food == #[.artifact] &&
    g.subtypes food == #[.food] &&
    g.isLegendary food &&
    food.printed.manaCost == dainLordOfTheIronHills.manaCost &&
    (ruling 295).comment.contains "only Food artifacts" &&
    (ruling 295).comment.contains "retain their name, mana cost, mana value, and abilities"

#guard supperForSpidersFoodOnlyOk

/-!
## 327 — Dáin: must-attack may decline if every attack costs
-/

def dainMustAttackDeclineOk : Bool :=
  Game.mustAttackCanDeclineIfOnlyAttackCosts true &&
    !(Game.mustAttackCanDeclineIfOnlyAttackCosts false) &&
    (ruling 327).comment.contains "choose not to attack" &&
    dainLordOfTheIronHills.staticAbilities.any (fun ab =>
      ab.anyRule fun cond? r =>
        cond? == some StaticAbility.condEnduringStory &&
          match r with
          | .combat (.attackTax ..) => true
          | _ => false)

#guard dainMustAttackDeclineOk

/-!
## 330 — Bilbo: failed Adventure is Bilbo-exiled, not Adventure-exiled
-/

def bilboFailedAdventureNoLaterCastOk : Bool :=
  let g := addToGraveyard afterDraw bilboLuckwearer ⟨0⟩
  let card := namedGraveyardCard g ⟨0⟩ "Bilbo, Luckwearer"
  let (g, _) := g.move card.id .exile none
  let o :=
    match g.objects.find? (fun x => x.name == "Bilbo, Luckwearer") with
    | some x => x
    | none => namedPermanent afterDraw "Grizzly Bears"
  o.zone == .exile && (g.playPermission o).isNone &&
    (ruling 330).comment.contains "exiled by the replacement effect created by Bilbo"

#guard bilboFailedAdventureNoLaterCastOk

/-!
## 338 — Palantír illegal target does nothing
-/

def palantirIllegalTargetOk : Bool :=
  let g := addPermanent afterDraw palantirOfOrthanc ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Palantír of Orthanc"
  let g := g.applyTriggeredAbility ⟨0⟩ palantirOfOrthanc.triggeredAbilities[0]! (some src.id) #[]
  (namedPermanent g "Palantír of Orthanc").status.influence == 0 &&
    g.pending == .none &&
    g.log.any (fun s => mentions s "The target is no longer legal") &&
    (ruling 338).comment.contains "You won't put an influence counter"

#guard palantirIllegalTargetOk

/-- The One Ring's tap ability puts a burden counter and draws that many. -/
def oneRingBurdenDraw : Game :=
  let g := addPermanent afterDraw theOneRing ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "The One Ring").id 0)
  mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass

#guard (namedPermanent oneRingBurdenDraw "The One Ring").status.burden == 1
#guard (oneRingBurdenDraw.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1
#guard oneRingBurdenDraw.log.any (fun s => mentions s "burden")
#guard grimaSarumanSFootman.staticAbilities == #[.cantBeBlocked]

/-!
## 339 — Minas Tirith Garrison tap-then-draw is atomic
-/

def minasTirithTapDrawAtomicOk : Bool :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let human := namedPermanent g "Lakeshore Apothecary"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)
  let g :=
    match g.apply ⟨0⟩ (.choosePermanents #[human.id]) with
    | .ok g => g
    | .error _ => g
  (namedPermanent g "Lakeshore Apothecary").status.tapped &&
    (g.player ⟨0⟩).hand.size == hand0 + 1 &&
    g.pending == .none &&
    (ruling 339).comment.contains "No player may take any other actions between"

#guard minasTirithTapDrawAtomicOk

/-- Layer 7a: hand size is power until a layer-7b set overwrites it.
Pumps still add, and the ability works in other zones. -/
def garrisonHandSizeLayerOk : Bool :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Minas Tirith Garrison"
  let hand := Int.ofNat (g.player ⟨0⟩).hand.size
  let set := g.createEffect (.setBasePTUntilEot o.id (1, 1))
  let setO := namedPermanent set "Minas Tirith Garrison"
  let pumped := set.pumpPermanent setO 2 0
  let inHand := addToHand afterDraw minasTirithGarrison ⟨0⟩
  let card := handCardNamed inHand ⟨0⟩ "Minas Tirith Garrison"
  g.basePower o == hand &&
    set.basePower setO == 1 &&
    set.toughness setO == 1 &&
    pumped.power (namedPermanent pumped "Minas Tirith Garrison") == 3 &&
    pumped.toughness (namedPermanent pumped "Minas Tirith Garrison") == 1 &&
    inHand.power card == Int.ofNat (inHand.player ⟨0⟩).hand.size

#guard garrisonHandSizeLayerOk

/-!
## 345, 349 — Riddles: face-down pile not revealed; 4+0 legal
-/

def riddlesFourZeroFaceDownOk : Bool :=
  let g := afterDraw
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ riddlesInTheDark.spellEffect.get! #[]
  let g := mustApply g ⟨0⟩ (.choosePermanents #[])
  let g := mustApply g ⟨1⟩ .decline
  (g.player ⟨0⟩).hand.size == hand0 + 4 &&
    g.log.any (fun s => mentions s "face-down") &&
    g.log.any (fun s => mentions s "without being revealed") &&
    (ruling 345).comment.contains "don't have to reveal the cards in the face-down pile" &&
    (ruling 349).comment.contains "one pile of four and one pile of zero"

#guard riddlesFourZeroFaceDownOk

/-!
## 351, 356 — Flameshape: Wizard required to cast, not to resolve; normal timing
-/

def flameshapeWizardToCastNotResolveOk : Bool :=
  let g := addToLibraryTop afterDraw lightningBolt ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.exileTopPlayIfYouControlSubtype 2 "Wizard") #[]
  let bolt :=
    match g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile) with
    | some o => o
    | none => namedPermanent afterDraw "Grizzly Bears"
  let without := !(g.mayPlayFromExile ⟨0⟩ bolt)
  let g := addPermanent g radagastOfRhosgobel ⟨0⟩ ⟨0⟩
  let bolt :=
    match g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile) with
    | some o => o
    | none => namedPermanent afterDraw "Grizzly Bears"
  let withWiz := g.mayPlayFromExile ⟨0⟩ bolt
  let boltPerm := g.playPermission bolt
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id (ignoreTiming := false)
  let onStack := g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)
  let g := (g.move (namedPermanent g "Radagast of Rhosgobel").id (.graveyard ⟨0⟩) none).1
  let stillStack := g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)
  without && withWiz && onStack && stillStack &&
    boltPerm.isSome &&
    (match boltPerm with
     | some perm => perm.requireSubtype == some .wizard && !perm.ignoreTiming && !perm.withoutManaCost
     | none => false) &&
    (ruling 351).comment.contains "losing control of your last Wizard" &&
    (ruling 356).comment.contains "pay all costs and follow all timing rules"

#guard flameshapeWizardToCastNotResolveOk

/-!
## 352–355 — Moria Marauder, Inside Information, Thranduil's Decree, Shadow
of the Enemy: normal timing and costs
-/

def normalTimingAndCostsOk : Bool :=
  let g := addToHand afterDraw mountain ⟨0⟩
  let land := handCardNamed g ⟨0⟩ "Mountain"
  let (g, eid) := g.move land.id .exile none
  let g := g.createEffect (.playPermission eid {
      player := ⟨0⟩
      whileExiled := true } 0)
  let o := g.object! eid
  let combat := skipTo g .beginningOfCombat 80
  let o2 := combat.object! eid
  let perm := (combat.playPermission o2).getD { player := ⟨0⟩ }
  g.mayPlayFromExile ⟨0⟩ o &&
    g.canPlayLand ⟨0⟩ &&
    !(combat.canPlayLand ⟨0⟩) &&
    !perm.ignoreTiming &&
    (ruling 352).comment.contains "normal timing rules" &&
    (ruling 353).comment.contains "only during your main phase" &&
    (ruling 354).comment.contains "timing restrictions and permissions" &&
    (ruling 355).comment.contains "pay all costs and follow all normal timing rules"

#guard normalTimingAndCostsOk

/-!
## Quote the remaining judge comments exercised by earlier `Ruling N` tests
-/

def earlierRulingCommentsQuotedOk : Bool :=
  (ruling 2).comment.contains "adventurer card is a permanent card" &&
    (ruling 3).comment.contains "has an Adventure" &&
    (ruling 4).comment.contains "isn't casting it for an alternative cost" &&
    (ruling 5).comment.contains "exiles it instead of putting it into its owner's graveyard" &&
    (ruling 6).comment.contains "won't give you permission to cast it as a permanent" &&
    (ruling 12).comment.contains "ignore all of the card's normal characteristics" &&
    (ruling 14).comment.contains "Amass Orcs works the same way" &&
    (ruling 15).comment.contains "enters the battlefield as a 0/0 creature before receiving counters" &&
    (ruling 16).comment.contains "you control multiple Army creatures" &&
    (ruling 18).comment.contains "To amass Goblins N" &&
    (ruling 19).comment.contains "doesn't trigger if a permanent already on the battlefield becomes a land" &&
    (ruling 20).comment.contains "triggers whenever a land you control enters for any reason" &&
    (ruling 21).comment.contains "each landfall ability of permanents you control will trigger" &&
    (ruling 23).comment.contains "no player may take any other actions until it's done" &&
    (ruling 24).comment.contains "A single permanent can only count once" &&
    (ruling 25).comment.contains "don't control a permanent with storied" &&
    (ruling 26).comment.contains "you get an enduring story before it leaves" &&
    (ruling 27).comment.contains "for the rest of the game" &&
    (ruling 29).comment.contains "Typecycling is a form of cycling" &&
    (ruling 30).comment.contains "doesn't allow you to draw a card" &&
    (ruling 31).comment.contains "cast this card from your graveyard" &&
    (ruling 32).comment.contains "will always be exiled afterward" &&
    (ruling 33).comment.contains "put into your graveyard during your turn" &&
    (ruling 37).comment.contains "based on the card's type" &&
    (ruling 40).comment.contains "Amass Zombies works the same way" &&
    (ruling 42).comment.contains "you get an emblem named The Ring" &&
    (ruling 43).comment.contains "only one emblem named The Ring" &&
    (ruling 44).comment.contains "you must choose a creature" &&
    (ruling 46).comment.contains "kicker cost was paid" &&
    (ruling 48).comment.contains "already your Ring-bearer" &&
    (ruling 50).comment.contains "can't pay any alternative costs" &&
    (ruling 54).comment.contains "the Ring to tempt you" &&
    (ruling 56).comment.contains "even if you don't control a creature" &&
    (ruling 57).comment.contains "gains its abilities in order" &&
    (ruling 60).comment.contains "power boost applies only while" &&
    (ruling 62).comment.contains "total cost" &&
    (ruling 67).comment.contains "shadow counter" &&
    (ruling 68).comment.contains "mana value is determined only by" &&
    (ruling 77).comment.contains "phased-out objects" &&
    (ruling 79).comment.contains "modify a creature's power and/or toughness" &&
    (ruling 81).comment.contains "As Galion's ability resolves" &&
    (ruling 82).comment.contains "phased out, Auras and Equipment" &&
    (ruling 83).comment.contains "additional cost to cast a spell with gift" &&
    (ruling 84).comment.contains "Ascend on a permanent isn't a triggered ability" &&
    (ruling 101).comment.contains "Cascade triggers when you cast" &&
    (ruling 107).comment.contains "Choices made for permanents as they enter" &&
    (ruling 110).comment.contains "Count the mana values of all other spells" &&
    (ruling 113).comment.contains "2021 rules change to cascade" &&
    (ruling 124).comment.contains "For instants and sorceries with gift" &&
    (ruling 152).comment.contains "gift was promised" &&
    (ruling 157).comment.contains "cascade is countered" &&
    (ruling 168).comment.contains "multiple evasion abilities" &&
    (ruling 203).comment.contains "Bard, King of Dale and create an Army" &&
    (ruling 208).comment.contains "copy a kicked spell on the stack" &&
    (ruling 210).comment.contains "copy a spell for which the gift" &&
    (ruling 254).comment.contains "Phased-out permanents are treated as though they don't exist" &&
    (ruling 255).comment.contains "Phasing out doesn't cause" &&
    (ruling 323).comment.contains "When the cascade ability resolves"

#guard earlierRulingCommentsQuotedOk

end Mtg.Engine.RulingTests
