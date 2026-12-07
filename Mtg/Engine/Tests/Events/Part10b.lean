import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase43Item3EventAlignment

namespace Part10G7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def noTrampleScope : ObjectScope := .creaturesWithout #[Keyword.trample]

-- 3a. Historical-slice `Core.controlChanged`:
--     (i) Pre-`events[0]` (`quiet`) filter `.control p1` (`noTrampleScope`) on `p0`'s `bear` that expires at `events[0]` (`clearEOT`):
--         `g.controllerOf` is `some p0` now, yet `controlChanged` is `true` (while a `hero` with printed `trample := true` has `controlChanged == false`!)
private def trampleHeroDef : CardDef := { hero with keywords := #[Keyword.trample] }

#guard
  let constructScope : ObjectScope := .permanentsOfSubtype p0 .construct
  let constructDef : CardDef := creature "P43i3 Construct" ManaCost.empty #[.construct] 2 2
  let gCtrlPre0 :=
    quiet
      ((addPermanent (addPermanent g4 bear p0 p0) trampleHeroDef p0 p0).createEffect
        (.layered noTrampleScope (.control p1) .untilEndOfTurn) (cause := some testCause))
  let preBearId := (gCtrlPre0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let preTrampleId := (gCtrlPre0.permanentsOf p0).find? (·.name == trampleHeroDef.name) |>.get!.id
  let gCtrlPreExpired := gCtrlPre0.clearEOT
  --     (ii) Pre-`events[0]` (`quiet`) `noTrampleScope` `.control p1` STILL in `activeEffects`, then `bear` copies `trampleHeroDef`
  --          in Layer 1 so current controller is `p0` again -> `controlChanged` is STILL `true`!
  let gCtrlStill0 :=
    quiet
      ((addPermanent g4 bear p0 p0).createEffect
        (.layered noTrampleScope (.control p1) .indefinite) (cause := some testCause))
  let stillBearId := (gCtrlStill0.permanentsOf p1)[0]!.id
  let gCtrlGainedTrample :=
    gCtrlStill0.createEffect
      (.layered (.objects #[stillBearId]) (.copy trampleHeroDef) .indefinite)
      (cause := some testCause)
  --     (iii) Creature enters in `g.events` under a pre-`events[0]` `.whileSourceOnBattlefield src.id` filter `.control p1`,
  --           and `src` later leaves the battlefield -> `controlChanged` is `true`!
  let gCtrlArr0 := addPermanent g4 constructDef p1 p1
  let ctrlSrcId := (gCtrlArr0.permanentsOf p1)[0]!.id
  let gCtrlArr1 :=
    quiet
      (gCtrlArr0.createEffect
        (.layered constructScope (.control p1) (.whileSourceOnBattlefield ctrlSrcId))
        (cause := some testCause))
  let gCtrlArr2 := addPermanent gCtrlArr1 constructDef p0 p0
  let arrivedConstructId :=
    ((gCtrlArr2.permanentsOf p1).filter (fun o => o.id != ctrlSrcId))[0]!.id
  let (gCtrlArrSrcGone, _) := gCtrlArr2.move ctrlSrcId (.graveyard p1) none (cause := some testCause)
  let item3aOk :=
    gCtrlPreExpired.controllerOf (gCtrlPreExpired.object! preBearId) == some p0 &&
    gCtrlPreExpired.controlChanged (gCtrlPreExpired.object! preBearId) &&
    !gCtrlPreExpired.controlChanged (gCtrlPreExpired.object! preTrampleId) &&
    gCtrlGainedTrample.controllerOf (gCtrlGainedTrample.object! stillBearId) == some p0 &&
    gCtrlGainedTrample.controlChanged (gCtrlGainedTrample.object! stillBearId) &&
    gCtrlArrSrcGone.controllerOf (gCtrlArrSrcGone.object! arrivedConstructId) == some p0 &&
    gCtrlArrSrcGone.controlChanged (gCtrlArrSrcGone.object! arrivedConstructId)
  -- 3b. Dead `before.id` cleanup (`after.id != some bid` leaves no ghost `missingObjs` entry in `toZ`)
  --     and pre-existence state (`controllerOfAt obj 0 == none` and `objectZoneAndPhasedOutAt? obj.id 0 == none`
  --     before `.created`, initial `.materializeObject`, or newly-allocated `.moved`, while same-ID `.moved` preserves pre-move state):
  -- (i) Token created after `events[0]`, initial `.materializeObject` after `events[0]`, and card moved `.hand -> .battlefield` after `events[0]`:
  let (gTokAfter0, tokObj) := g4.createOneToken p0 bear (cause := some testCause)
  let tokId := tokObj.id
  let gHand0 := insertObject (quiet g4) bear p0 (.hand p0)
  let handCardId := (gHand0.player p0).hand.back!
  let (gMovedAfter0, bfNewId) := gHand0.move handCardId .battlefield (some p0) (cause := some testCause)
  -- Dead `before.id` check: `src` on battlefield has `.whileInZone deadBid (.graveyard p0)` `.control p1`;
  -- moving `deadBid` from `.battlefield` to `.graveyard p0` allocates `newGyId != deadBid`, so `deadBid` is `.outside` (NOT in `.graveyard p0`!):
  let gDeadBid0 := quiet (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
  let deadBid := (gDeadBid0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let watchBearId := (gDeadBid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let (gDeadBid1, newGyId) := gDeadBid0.move deadBid (.graveyard p0) none (cause := some testCause)
  let gDeadBid2 :=
    gDeadBid1.createEffect
      (.layered (.objects #[watchBearId]) (.control p1) (.whileInZone deadBid (.graveyard p0)))
      (cause := some testCause)
  let gDeadBid3 := gDeadBid2.gainLife p0 1 (cause := some testCause)
  -- (ii) `isInitial` on `.materializeObject`:
  --      In-place `.materializeObject olderPreBear` stamps `isInitial := false`, so `objectZoneAndPhasedOutAt?`
  --      preserves pre-event `.battlefield` state at index 0.
  let gMatRef0 := quiet (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
  let olderPreBear := (gMatRef0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let newerPreHero := (gMatRef0.permanentsOf p0).find? (·.name == hero.name) |>.get!
  let gMatRef1 :=
    (gMatRef0.record (GameEvent.tapped gMatRef0.turnNumber (gMatRef0.snapshot newerPreHero) (cause := testCause))).change
      (.materializeObject olderPreBear)
  let item3bOk :=
    gTokAfter0.objectZoneAndPhasedOutAt? tokId 0 == none &&
    gHand0.objectZoneAndPhasedOutAt? handCardId 0 == none &&
    gMovedAfter0.objectZoneAndPhasedOutAt? bfNewId 1 == none &&
    newGyId != deadBid &&
    gDeadBid3.controllerOf (gDeadBid3.object! watchBearId) == some p0 &&
    olderPreBear.id.raw < newerPreHero.id.raw &&
    gMatRef1.objectZoneAndPhasedOutAt? olderPreBear.id 0 == some (Zone.battlefield, false) &&
    gMatRef1.controllerOf (gMatRef1.object! olderPreBear.id) == some p0
  mustHold "3a.historicalControlChanged" item3aOk &&
  mustHold "3b.deadBeforeIdAndPreExistence" item3bOk &&
  mustHold "3.replay" (replayOk #[gTokAfter0])

#guard
  -- 3c. `Phasing`:
  --     (i) Pre-`events[0]` (`phasedOutEventIdx == none`, `phasedOutController == some p1`) phased-out permanent
  --         under departed `p1` phases in when `startNextTurnAndBegin` skips `p1` (`p0 -> p2`, emitting `departedTurnSkipped`);
  --     (ii) Taking an EXTRA turn for `p2` does NOT skip departed `p1`'s regular turn (CR 500.7)!
  let gPhTmp := addPermanent (mustApply g4 p1 .concede) bear p0 p1
  let phTarget := (gPhTmp.objects.filter (fun o => o.zone == .battlefield && o.name == bear.name))[0]!
  let gPhSkip0 := quiet (gPhTmp.phaseOut phTarget (cause := some testCause))
  let phSkipId := phTarget.id
  let gPhSkipRegular := gPhSkip0.startNextTurnAndBegin
  let gPhSkipOnExtra :=
    (gPhSkip0.record (GameEvent.extraTurnAdded gPhSkip0.turnNumber p2 (cause := testCause))).startNextTurnAndBegin
  let item3cOk :=
    (gPhSkip0.object! phSkipId).status.phasedOut &&
    gPhSkipRegular.activePlayer == p2 &&
    gPhSkipRegular.events.any (fun ev =>
      match ev.change with
      | .rules (.permanent (.phasedIn eo _)) => eo.id == some phSkipId
      | _ => false) &&
    (gPhSkipRegular.followMovedToZone? phSkipId (· == .exile)).isSome &&
    gPhSkipOnExtra.activePlayer == p2 &&
    (gPhSkipOnExtra.object! phSkipId).status.phasedOut
  let gFullHist3 :=
    ((addPermanent (addPermanent g4 bear p0 p0) trampleHeroDef p0 p0).createEffect
      (.layered noTrampleScope (.control p1) .untilEndOfTurn) (cause := some testCause)).clearEOT
  mustHold "3c.phasingPreLogAndExtraGuard" item3cOk &&
  mustHold "3.replay" (replayOk #[gFullHist3])

end Part10G7

end Phase43Item3EventAlignment

section Phase43Item4EventAlignment

namespace Part10G8

private def p0 : PlayerId := ⟨0⟩

private def g2 := miniAfterDraw

private def stillPayable (g0 : Game) : Bool :=
  g0.sourceStillPayable g0.proposedSpell.get!

private def storyPowerExhaustDef : CardDef := {
  creature "P43i4 Dynamo" ManaCost.empty #[.construct] 2 2 with
  activatedAbilities := #[
    -- idx 0: `removeStoryCounter` + `exhaust` mana ability
    { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self]
      tag? := some .exhaust
      lifetimeLimit? := some 1
      effect := { Effect.addMana #[.colored .blue] with } },
    -- idx 1: `powerUp` + `timing := .sorcery` mana ability costing `{2}`
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      tag? := some .powerUp
      lifetimeLimit? := some 1
      timing := .sorcery
      effect := { Effect.addMana #[.colored .red, .colored .red, .colored .red] with } }
  ]
}

private def selfSacManaAndManaAbDef : CardDef := {
  name := "P43i4 LotusAltar"
  types := #[.artifact]
  staticAbilities := #[.otherPowerUpCostsLess 1]
  activatedAbilities := #[
    -- idx 0: mana-only activated ability `{2}: Gain 3 life.` (does NOT need battlefield source at CR 601.2h!)
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      effect := Effect.gainLife 3 },
    -- idx 1: `{2}, {T}: Gain 3 life.` (DOES need battlefield source `{T}`!)
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf]
      effect := Effect.gainLife 3 },
    -- mana def 0: `{T}: Add {C}.`
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
    -- mana def 1: `{T}, Sacrifice: Add three mana of any one color.`
    ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
      (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
  ]
}

-- Add only `{1}` colorless mana so `dynObj`'s `{2}` `powerUp` mana ability requires `altarObj`'s `.otherPowerUpCostsLess 1` reduction!
private def gParity0 :=
  ((addPermanent (addPermanent g2 storyPowerExhaustDef p0 p0) selfSacManaAndManaAbDef p0 p0).addMana p0 .colorless 1)

private def dynObj := (gParity0.permanentsOf p0).find? (·.name == storyPowerExhaustDef.name) |>.get!

private def gWithStory := gParity0.recordPutCounters dynObj.id .story 2 (some p0) (cause := some testCause)

private def gExhaust1 : Game :=
  match gWithStory.activateManaAbility p0 dynObj.id 0 #[.colored .blue] with
  | .ok g => g
  | .error e => panic! e

private def gPowerUp1 : Game :=
  match gExhaust1.activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red] with
  | .ok g => g
  | .error e => panic! e

-- Propose ability 0 (`{2}: Gain 3 life`, no `{T}`), check `manaSourcesForProposed` includes `altarId` (only `{C}`, NOT the self-sac colors!),
-- sacrifice `altarObj` for `{W}{W}{W}` during CR 601.2g, check `stillPayable == true`, and `.pay`!
private def gAltarBase := addPermanent g2 selfSacManaAndManaAbDef p0 p0

private def altarId := (gAltarBase.permanentsOf p0).find? (·.name == selfSacManaAndManaAbDef.name) |>.get!.id

private def gAltarProp0 := mustApply gAltarBase p0 (.activate altarId 0)

private def gAltarSacForMana : Game :=
  match gAltarProp0.activateManaAbility p0 altarId 1 #[.colored .white, .colored .white, .colored .white] with
  | .ok g => g
  | .error e => panic! e

private def gAltarPaid := mustApply gAltarSacForMana p0 .pay

-- 4d. `tapForMana` rejects unusable mana abilities (`"cannot produce"`) instead of falling back past `manaAbilityDefUsable`
--     while still advancing to a later usable mana ability, AND `.crew` / `.zemoBoast` clear battlefield-source reservation once paid:
private def p1 : PlayerId := ⟨1⟩

private def crewManaChariotDef : CardDef := {
  name := "P43i4 ManaChariot"
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 3 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 5 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 0)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 7 },
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
    ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
      (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
  ]
}

private def gCrBase := addPermanent (addPermanent g2 crewManaChariotDef p0 p0) bear p0 p0

private def chariotId := (gCrBase.permanentsOf p0).find? (·.name == crewManaChariotDef.name) |>.get!.id

private def pilotId := (gCrBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def gCrSac1 := mustApply gCrBase p0 (.activate chariotId 1)

private def gCrSac2 : Game :=
  match gCrSac1.activateManaAbility p0 chariotId 1 #[.colored .red, .colored .red, .colored .red] with
  | .ok g => g
  | .error e => panic! e

private def gCrSac3 := mustApply gCrSac2 p0 .pay

#guard
  -- 4a. Resolving stack-object `forObject` priority (`resolvingAbility` / `resolvingSpell` ahead of permanent `sourceId`
  --     in `Decisions.payGeneric` / `ResolutionChoices.mayPaySymbolsThen` / `Interpreter` `.nivPay`) AND `spellCast`-bounded
  --     `manaSpentOn`, `treasureManaSpentOn`, `legendaryManaSpentOn`, and `ancestryManaSpentOn`:
  let ancestryLandDef : CardDef := {
    name := "P43i4 PathOfAncestry"
    types := #[.land]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let legManaArtifactDef : CardDef := {
    name := "P43i4 MoxRelic"
    supertypes := #[.legendary]
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let treasureDef : CardDef := {
    name := "P43i4 Treasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { Effect.addMana #[.colorless] with }
    }]
  }
  let gBound0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g2 ancestryLandDef p0 p0) legManaArtifactDef p0 p0) treasureDef p0 p0)
      bear p0 .stack (some p0)
  let ancId := (gBound0.permanentsOf p0).find? (·.name == ancestryLandDef.name) |>.get!.id
  let legSrcId := (gBound0.permanentsOf p0).find? (·.name == legManaArtifactDef.name) |>.get!.id
  let trSrcId := (gBound0.permanentsOf p0).find? (·.name == treasureDef.name) |>.get!.id
  let castSpellObj := (gBound0.objects.filter (·.zone == .stack)).back!
  -- Cast `castSpellObj` spending ONLY 1 plain unattributed mana BEFORE `spellCast`, then spend Treasure, Legendary, and Ancestry mana
  -- with `forObject := some castSpellObj.id` AFTER `spellCast` (during resolution, e.g. `.mayPayGeneric`):
  let gPreCastSpent :=
    ((gBound0.addMana p0 .colorless 1).record
      (GameEvent.manaSpent gBound0.turnNumber p0 #[{ mana := .colorless }] (forObject := some castSpellObj.id)))
  let gCastRecorded :=
    gPreCastSpent.record
      (GameEvent.spellCast gPreCastSpent.turnNumber p0 (gPreCastSpent.snapshot castSpellObj) (.hand p0))
  let postUnits : Array ManaUnit := #[
    { mana := .colorless, source := some trSrcId, fromTreasure := true },
    { mana := .colorless, source := some legSrcId, restriction := some .legendarySpell },
    { mana := .colorless, source := some ancId }
  ]
  let gPostCastSpent :=
    (gCastRecorded.record (GameEvent.manaAdded gCastRecorded.turnNumber p0 postUnits)).record
      (GameEvent.manaSpent gCastRecorded.turnNumber p0 postUnits (forObject := some castSpellObj.id))
  -- Also check `Action.payGeneric` (`chooseBool` with generic mana cost) under `resolvingAbility := some abObj.id` (`abObj.sourceId == some ancId`):
  let (gPayGen0, abObj) := (gBound0.addMana p0 .colorless 1).allocStackAbility (gBound0.object! ancId) p0
  let prePayGenIdx := gPayGen0.events.size
  let gPayGenPrompt :=
    gPayGen0.changes #[
      .pushContinuationFrame { resolvingAbility := some abObj.id },
      .pending (.resolutionChoice p0 (.chooseBool "may pay {1}"
        (cost? := some (CostSpec.ofGeneric 1))
        (defaultAns := .payManaForAgent) (kind := .interp true none))) ]
  let gPayGenDone := mustApply gPayGenPrompt p0 .payGeneric
  let payGenAttributedToAb :=
    (gPayGenDone.events.extract prePayGenIdx gPayGenDone.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.manaSpent _ _ forObj)) => forObj == some abObj.id && forObj != some ancId
      | _ => false
  let item4aOk :=
    GameEvent.manaSpentOn gPostCastSpent.events castSpellObj.id == 1 &&
    !GameEvent.treasureManaSpentOn gPostCastSpent.events castSpellObj.id &&
    !GameEvent.legendaryManaSpentOn gPostCastSpent.events castSpellObj.id &&
    !gPostCastSpent.ancestryManaSpentOn castSpellObj.id &&
    payGenAttributedToAb
  mustHold "4a.forObjAndCastManaBounds" item4aOk &&
  mustHold "4.replay" (replayOk #[gPostCastSpent]) &&
  mustHold "4.replay" (replayOk #[gPayGenDone])

#guard
  let canAct0 (g0 : Game) (oid : ObjectId) : Bool :=
    let o := g0.object! oid
    g0.canActivate p0 o (g0.activatedAbilitiesOf o)[0]!
  -- 4b. Battlefield-source & mixed graveyard/hand cost-zone guards (`.crew` & `.zemoBoast` off-battlefield rejected,
  --     `fromGy && fromHand` and `(fromGy || fromHand) && needsBattlefieldSource` rejected, while graveyard
  --     `sacrificeAnotherCreatureOrArtifact` remains legal):
  let crewCardDef : CardDef := {
    name := "P43i4 Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 1)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 1
    }]
  }
  let mixedGyHandDef : CardDef := {
    creature "P43i4 MixedGyHand" ManaCost.empty #[.spirit] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self, .discard (.exact 1) .self]
      activeZones := #[.graveyard, .hand]
      effect := Effect.gainLife 1
    }]
  }
  let mixedGyTapDef : CardDef := {
    creature "P43i4 MixedGyTap" ManaCost.empty #[.zombie] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .mana (ManaCost.ofGeneric 1)]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 1
    }]
  }
  let gySacOtherDef : CardDef := {
    creature "P43i4 GyAltars" ManaCost.empty #[.cleric] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 2
    }]
  }
  let gZoneGuards0 :=
    (insertObject
      (insertObject
        (insertObject
          (insertObject
            (insertObject (readyControlledForTurn (addPermanent g2 bear p0 p0) p0) crewCardDef p0 (.graveyard p0))
            mixedGyHandDef p0 (.graveyard p0))
          mixedGyHandDef p0 (.hand p0))
        mixedGyTapDef p0 (.graveyard p0))
      gySacOtherDef p0 (.graveyard p0)).addMana p0 .colorless 2
  let gyIds := (gZoneGuards0.player p0).graveyard
  let crewGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == crewCardDef.name) |>.get!
  let mixGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == mixedGyHandDef.name) |>.get!
  let mixTapGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == mixedGyTapDef.name) |>.get!
  let gySacOtherId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == gySacOtherDef.name) |>.get!
  let mixHandId := (gZoneGuards0.player p0).hand.find? (fun id => (gZoneGuards0.object! id).name == mixedGyHandDef.name) |>.get!
  let bfFodderId := (gZoneGuards0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gGySacProp := mustApply gZoneGuards0 p0 (.activate gySacOtherId 0)
  let gGySacPaying := mustApply gGySacProp p0 .pay
  let gGySacPaid := mustApply gGySacPaying p0 (.sacrifice bfFodderId)
  let item4bOk :=
    !canAct0 gZoneGuards0 crewGyId &&
    !canAct0 gZoneGuards0 mixGyId &&
    !canAct0 gZoneGuards0 mixHandId &&
    !canAct0 gZoneGuards0 mixTapGyId &&
    canAct0 gZoneGuards0 gySacOtherId &&
    gGySacPaid.stack.size == 1 &&
    (gGySacPaid.followMovedToZone? bfFodderId (· == .graveyard p0)).isSome
  -- 4c. `Timing.isManaActivation` & `ManaAbilities` parity (modal activated abilities, `fromGy`/`fromHand`, `removeStoryCounter`,
  --     `powerUp` + `activationManaCost` + `powerUpActivations`, `exhaust` + `exhaustUsed`, `timing := .sorcery`, `turnLimit?`)
  --     AND CR 601.2g self-sacrificing mana abilities (`isPlainTap == false`, `manaSourcesForProposed` source reservation,
  --     and `sourceStillPayable` + `Action.pay` succeeding after sacrificing `src` to a CR 601.2g mana ability):
  let modalAddManaAb : ActivatedAbility :=
    ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[
      { Effect.addMana #[.colorless] with },
      Effect.gainLife 1
    ]
  mustHold "4b.zoneAndBattlefieldSourceGuards" item4bOk &&
  mustHold "4.replay" (replayOk #[gGySacPaid]) &&
  mustHold "4c.manaParityAndSelfSac6012g" (Game.isManaActivation modalAddManaAb)

#guard
  let gyAddManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self]
    activeZones := #[.graveyard]
    effect := { Effect.addMana #[.colorless] with }
  }
  let altarObj := (gParity0.permanentsOf p0).find? (·.name == selfSacManaAndManaAbDef.name) |>.get!
  -- Without a story counter, mana ability 0 on `dynObj` fails; with 2 story counters it succeeds once and sets `exhaustUsed` so a 2nd try fails!
  let noStoryFails := (gParity0.activateManaAbility p0 dynObj.id 0 #[.colored .blue]).toOption.isNone
  let exhaustSecondFails := (gExhaust1.activateManaAbility p0 dynObj.id 0 #[.colored .blue]).toOption.isNone
  -- `powerUp` + `onlyAsSorcery`: fails when `priority != p0` (non-sorcery), succeeds at sorcery speed paying reduced `{1}` (leaving `{U}` in pool!),
  -- increments `powerUpActivations`, and a 2nd `powerUp` try fails at `powerUpActivationLimit == 1`!
  let powerUpNonSorceryFails :=
    ((gExhaust1.change (.priority ⟨1⟩)).activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  let powerUpSecondFails :=
    (gPowerUp1.activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  -- CR 601.2g self-sacrificing mana ability on `altarObj` (mana def 0 is plain `{T}: Add {C}`, mana def 1 is `.tapSacrificeAddThreeOfOneColor`):
  let altarManaDef := (gParity0.manaAbilityDefs altarObj)[1]!
  let prop0SourcesIncludeAltar :=
    (gAltarProp0.manaSourcesForProposed p0 gAltarProp0.proposedSpell.get!).any
      (fun (o, ts) => o.id == altarId && ts == #[.colorless])
  mustHold "4c.manaParityAndSelfSac6012g" (Game.isManaActivation gyAddManaAb) &&
  mustHold "4c.manaParityAndSelfSac6012g" noStoryFails &&
  mustHold "4c.manaParityAndSelfSac6012g" ((gExhaust1.object! dynObj.id).status.story == 1) &&
  mustHold "4c.manaParityAndSelfSac6012g" (gExhaust1.exhaustUsed dynObj.id) &&
  mustHold "4c.manaParityAndSelfSac6012g" exhaustSecondFails &&
  mustHold "4c.manaParityAndSelfSac6012g" powerUpNonSorceryFails &&
  mustHold "4c.manaParityAndSelfSac6012g" (gPowerUp1.powerUpActivations dynObj.id == 1) &&
  mustHold "4c.manaParityAndSelfSac6012g" powerUpSecondFails &&
  mustHold "4c.manaParityAndSelfSac6012g" !altarManaDef.isPlainTap &&
  mustHold "4c.manaParityAndSelfSac6012g" prop0SourcesIncludeAltar &&
  mustHold "4c.manaParityAndSelfSac6012g" (stillPayable gAltarSacForMana) &&
  mustHold "4c.manaParityAndSelfSac6012g" (gAltarPaid.stack.size == 1)

#guard
  -- By contrast, proposing ability 1 (`{2}, {T}: Gain 3 life`) reserves `altarId` so `manaSourcesForProposed` excludes `altarId`
  -- and `activateManaAbility` refuses to sacrifice `altarId`!
  let gAltarTapProp := mustApply gAltarBase p0 (.activate altarId 1)
  let prop1SourcesIncludeAltar :=
    (gAltarTapProp.manaSourcesForProposed p0 gAltarTapProp.proposedSpell.get!).any (fun (o, _) => o.id == altarId)
  let sacTapSourceRejected :=
    (gAltarTapProp.activateManaAbility p0 altarId 1 #[.colored .white, .colored .white, .colored .white]).toOption.isNone
  let cannotProduceErr (res : Except String Game) : Bool :=
    match res with
    | .error msg => mentions msg "cannot produce"
    | .ok _ => false
  let tapNoStoryCannotProduce := cannotProduceErr (gParity0.tapForMana p0 dynObj.id (.colored .blue))
  let tapExhaustedCannotProduce := cannotProduceErr (gExhaust1.tapForMana p0 dynObj.id (.colored .blue))
  let tapNonSorceryCannotProduce :=
    cannotProduceErr ((gExhaust1.change (.priority p1)).tapForMana p0 dynObj.id (.colored .red))
  let tapPowerUpUsedCannotProduce := cannotProduceErr (gPowerUp1.tapForMana p0 dynObj.id (.colored .red))
  mustHold "4c.manaParityAndSelfSac6012g" ((gAltarPaid.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gAltarSacForMana]) &&
  mustHold "4.replay" (replayOk #[gAltarPaid]) &&
  mustHold "4c.manaParityAndSelfSac6012g" !prop1SourcesIncludeAltar &&
  mustHold "4c.manaParityAndSelfSac6012g" sacTapSourceRejected &&
  mustHold "4.replay" (replayOk #[gAltarTapProp]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapNoStoryCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapExhaustedCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapNonSorceryCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapPowerUpUsedCannotProduce &&
  mustHold "4.replay" (replayOk #[gExhaust1]) &&
  mustHold "4.replay" (replayOk #[gPowerUp1])

#guard
  let dualBlueDef : CardDef := {
    name := "P43i4 DualWell"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf], tag? := some .exhaust, lifetimeLimit? := some 1
        effect := { Effect.addMana #[.colored .blue] with } },
      { cost := CostSpec.ofItems #[.tapSelf, .payLife (.const 1)]
        effect := { Effect.addMana #[.colored .blue] with } }
    ]
  }
  let gDual0 := addPermanent g2 dualBlueDef p0 p0
  let dualId := (gDual0.permanentsOf p0).find? (·.name == dualBlueDef.name) |>.get!.id
  let gDual1 := mustApply gDual0 p0 (.tapForMana dualId (.colored .blue))
  let gDualUntapped := gDual1.untapPermanent (gDual1.object! dualId) (cause := some testCause)
  let gDual2 := mustApply gDualUntapped p0 (.tapForMana dualId (.colored .blue))
  let gCrCombat := mustApply (mustApply gCrBase p0 .pass) p1 .pass
  let agentChoosesCrewMana :=
    match Agent.choose gCrCombat p0 with
    | some (.activate id 0) => id == chariotId
    | _ => false
  let gCrStep1 := mustApply gCrBase p0 (.activate chariotId 0)
  let crUnreservedAtMana := !gCrStep1.proposedNeedsBattlefieldSource gCrStep1.proposedSpell.get!
  let crInManaSources :=
    (gCrStep1.manaSourcesForProposed p0 gCrStep1.proposedSpell.get!).any (fun (o, _) => o.id == chariotId)
  let agentTapsChariot :=
    match Agent.choose gCrStep1 p0 with
    | some (.tapForMana id .colorless) => id == chariotId
    | _ => false
  let gCrStep2 := mustApply gCrStep1 p0 (.tapForMana chariotId .colorless)
  let gCrStep3 := mustApply gCrStep2 p0 .pay
  let gCrStep4 := mustApply gCrStep3 p0 (.choosePermanents #[pilotId])
  let gCrZero1 := mustApply gCrBase p0 (.activate chariotId 2)
  let gCrZero2 := mustApply gCrZero1 p0 (.tapForMana chariotId .colorless)
  let gCrZero3 := mustApply gCrZero2 p0 .pay
  let gCrZero4 := mustApply gCrZero3 p0 (.choosePermanents #[])
  let gCrTap1 := mustApply gCrBase p0 (.activate chariotId 3)
  let crTapStillReserved :=
    gCrTap1.proposedNeedsBattlefieldSource gCrTap1.proposedSpell.get! &&
    (gCrTap1.tapForMana p0 chariotId .colorless).toOption.isNone &&
    (gCrTap1.activateManaAbility p0 chariotId 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual1.player p0).life == 20) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gDual1.exhaustUsed dualId) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual2.player p0).life == 19) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual2.player p0).manaPool.blue == 2) &&
  mustHold "4.replay" (replayOk #[gDual2]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" agentChoosesCrewMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crUnreservedAtMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crInManaSources &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" agentTapsChariot &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrStep4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrStep4.object! chariotId).status.tapped) &&
  mustHold "4.replay" (replayOk #[gCrStep4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrZero4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrZero4.object! chariotId).status.tapped) &&
  mustHold "4.replay" (replayOk #[gCrZero4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crTapStillReserved &&
  mustHold "4.replay" (replayOk #[gCrTap1]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gCrSac2) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gCrSac3)

#guard
  let gCrSac4 := mustApply gCrSac3 p0 (.choosePermanents #[pilotId])
  let black15Def : CardDef :=
    creature "P43i4 Black15" { symbols := Array.replicate 15 (.colored .black) } #[.horror] 2 2
  let boastManaZemoDef : CardDef := {
    creature "P43i4 ManaZemo" ManaCost.empty #[.human, .villain] 3 3 with
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .exile (.totalManaSymbolsAtLeast (some .black) (.const 15)) .yourGraveyard (.filter (.all #[.hasColor (.literal .black), .isKind .card]))], effect := Effect.gainLife 4, tag? := some .boast },
      ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
        (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
    ]
  }
  let gZm0 := insertObject (addPermanent g2 boastManaZemoDef p0 p0) black15Def p0 (.graveyard p0)
  let zemoObj := (gZm0.permanentsOf p0).find? (·.name == boastManaZemoDef.name) |>.get!
  let zemoId := zemoObj.id
  let black15Id := (gZm0.player p0).graveyard.back!
  let gZmBase := gZm0.record (GameEvent.attacked gZm0.turnNumber p0 (gZm0.snapshot zemoObj) p1)
  let gZm1 := mustApply gZmBase p0 (.activate zemoId 0)
  let zmUnreservedAtMana := !gZm1.proposedNeedsBattlefieldSource gZm1.proposedSpell.get!
  let gZm2 : Game :=
    match gZm1.activateManaAbility p0 zemoId 0 #[.colored .black, .colored .black, .colored .black] with
    | .ok g => g
    | .error e => panic! e
  let gZm3 := mustApply gZm2 p0 .pay
  let gZm4 := mustApply gZm3 p0 (.choosePermanents #[black15Id])
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrSac4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrSac4.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gCrSac2]) &&
  mustHold "4.replay" (replayOk #[gCrSac3]) &&
  mustHold "4.replay" (replayOk #[gCrSac4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" zmUnreservedAtMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gZm2) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gZm3) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gZm4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gZm4.boastUsedThisTurn zemoId) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gZm4.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gZm2]) &&
  mustHold "4.replay" (replayOk #[gZm3]) &&
  mustHold "4.replay" (replayOk #[gZm4])

end Part10G8

end Phase43Item4EventAlignment

section Phase44Item1EventAlignment

namespace Part10G9

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def p2AnchorDef : CardDef := { name := "P44i1 P2Anchor", types := #[.artifact] }

#guard
  let legBearDef : CardDef := { bear with supertypes := #[.legendary] }
  let legHeroDef : CardDef := { hero with supertypes := #[.legendary] }
  let leyADef : CardDef := { name := "P44i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P44i1 LeyB", types := #[.enchantment] }
  -- 1a(i). Multi-group legend invalidation across consecutive `checkSBACountedWithLeaves` calls:
  --        Pause on 2-group legend batch (`grp1` + `grp2`), set `p1` to 0 life, and invalidate `grp1` so
  --        `checkSBACountedWithLeaves` flushes `grp1` and re-pauses on `grp2` with `.sbaFixpoint` chained on `g.tasks`;
  --        subsequently invalidating `grp2` still runs the queued `.sbaFixpoint`, eliminates `p1`, and restores `.mayPayGeneric p0 1`!
  let gTwoGrp0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
        legHeroDef p0 p0)
      legHeroDef p0 p0
  let gTwoPaused0 := gTwoGrp0.checkSBA
  let grp1CopyId := match gTwoPaused0.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let (gGrp1Inv0, _) :=
    (gTwoPaused0.setLifeTotal p1 0).move grp1CopyId .exile none (cause := some testCause) (suppressInteractive := true)
  let payGen1 (q : PlayerId) : Pending :=
    .resolutionChoice q (.chooseBool "may pay {1}"
      (cost? := some (CostSpec.ofGeneric 1))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let (gRepMid1, repDid1, _) :=
    gGrp1Inv0.checkSBACountedWithLeaves
      (savedIn := some (payGen1 p0)) (departedIn := #[p2])
  let grp2CopyId := match gRepMid1.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999998⟩
  let (gGrp2Inv, _) := gRepMid1.move grp2CopyId .exile none (cause := some testCause) (suppressInteractive := true)
  let (gRepAfterSecondFlush, _, _) := gGrp2Inv.checkSBACountedWithLeaves
  let gRepDrained := gRepAfterSecondFlush.drainPendingContinuations
  -- 1a(ii). `isPreProposalCheckpointBatch` across `flushDismissedPausedBatch`, `.restorePending`,
  --         and `applyDeferredProposalRewind` when a proposal started inside an already-open batch `preCkptBid`
  --         is aborted by a departure that pauses on its own departure batch `depBid`:
  let preCkptBid : BatchId := ⟨9441⟩
  let gPreB0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p3 p3) p2AnchorDef p2 p2)
          bear p2 p2)
        leyADef p0 p0)
      leyBDef p0 p0
  let preTargetBear := (gPreB0.permanentsOf p3)[0]!
  let preP2Anchor := (gPreB0.permanentsOf p2).find? (·.name == p2AnchorDef.name) |>.get!
  let preP2Bear := (gPreB0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let preLeyA := (gPreB0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let preLeyB := (gPreB0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let preRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some preLeyA, counterKind := some .plusOnePlusOne }
  let preRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some preLeyB, counterKind := some .plusOnePlusOne }
  let gPreBLink := addPermanent gPreB0 bear p0 p0
  let p0LinkBear := (gPreBLink.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gPreB1 :=
    ((((gPreBLink.exileUntilSourceLeaves (some preP2Bear.id) p0LinkBear (cause := some testCause)).createEffect
      (.layered (.objects #[preTargetBear.id]) (.control p0) (.whileSourceOnBattlefield preP2Anchor.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := preRidA, source := some preLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := preRidB, source := some preLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let gPreBOpen :=
    gPreB1.changes #[
      .pauseBatch preCkptBid (some testCause) none (some {
        objects := gPreB1.objects, players := gPreB1.players, effects := gPreB1.activeEffects,
        pending := .none, stack := gPreB1.stack }),
      .pushContinuationFrame {},
      .pushTask (.work (.closeBatch preCkptBid gPreB1.events.size)),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gPreB2, preAb) := gPreBOpen.putStackAbility preTargetBear p0 (abilityEffect := some (Effect.gainLife 1))
  let preProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := preAb.id, original := preAb
    originalSnapshot := gPreB2.snapshot preAb, kind := .activatedAbility
    sourceId := some preTargetBear.id, resolutionCast := true
  }
  let gPreBProposed := gPreB2.changes #[.proposedSpell (some preProp), .pending (.chooseX p0)]
  let gPreBPausedOnDep := mustApply gPreBProposed p2 .concede
  let depBatchId := gPreBPausedOnDep.currentBatch.map Prod.fst
  let gPreBResolved := mustApply gPreBPausedOnDep p0 (.chooseReplacement preRidA)
  let item1aOk :=
    repDid1 &&
    !gRepMid1.tasks.isEmpty &&
    (gRepDrained.player p1).leftTheGame &&
    gRepDrained.pending == payGen1 p0 &&
    depBatchId.isSome && depBatchId != some preCkptBid &&
    (gPreBResolved.player p2).leftTheGame &&
    gPreBResolved.proposedSpell.isNone &&
    gPreBResolved.proposalCheckpoints.isEmpty &&
    gPreBResolved.currentBatch.isNone &&
    (gPreBResolved.player p0).life == 27
  mustHold "1a.repauseChainAndPreCkptBatch" item1aOk &&
  mustHold "1.replay" (replayOk #[gRepMid1]) &&
  mustHold "1.replay" (replayOk #[gRepDrained]) &&
  mustHold "1.replay" (replayOk #[gPreBPausedOnDep]) &&
  mustHold "1.replay" (replayOk #[gPreBResolved])

#guard
  let nonAttGrantorDef : CardDef := { name := "P44i1 RelicGrantor", types := #[.artifact] }
  -- 1b. `Leaving.preBatchLegendSnapshotValid`:
  --     (i) Harmless Layer 5/7, non-static `.abilities` on filter/objects scopes, opponent filter-scope static effects,
  --         and `.player (.leftGame p2)` on `curPreG` keep `p0`'s snapshot-backed `.chooseLegend` valid!
  --     (ii) `openBatchPending` fallback when `g.pending` is `.none` and `false` on empty `promptIds`:
  let gLeg0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0)
          nonAttGrantorDef p0 p0)
        p2AnchorDef p2 p2)
      p2AnchorDef p1 p1
  let legBears := ((gLeg0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let p0Grantor := (gLeg0.permanentsOf p0).find? (·.name == nonAttGrantorDef.name) |>.get!
  let p2Src := (gLeg0.permanentsOf p2)[0]!
  let gLegPaused :=
    ((((((gLeg0.createEffect
      (.layered (.objects legBears) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield p0Grantor.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p0) (.ptModify 1 1) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.objects legBears) (.colors .set { blue := true }) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p0) (.abilities { keywords := #[Keyword.flying] } .none) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p1) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).checkSBA)
  let gLegAfterP2 := mustApply gLegPaused p2 .concede
  let stashedBid : BatchId := ⟨gLegAfterP2.nextBatchId + 40⟩
  let gStashedLegendBatch :=
    gLegAfterP2.changes #[
      .pending .none,
      .pauseBatch stashedBid (some testCause) none (some {
        objects := gLegPaused.objects, players := gLegPaused.players, effects := gLegPaused.activeEffects,
        pending := .chooseLegend p0 bear.name legBears, stack := gLegPaused.stack }) ]
  let openBatchFallbackValid := gStashedLegendBatch.preBatchLegendSnapshotValid
  let emptyBid : BatchId := ⟨gLegAfterP2.nextBatchId + 41⟩
  let gEmptyPromptBatch :=
    g4.changes #[
      .pauseBatch emptyBid (some testCause) none (some {
        objects := g4.objects, players := g4.players, effects := g4.activeEffects,
        pending := .none, stack := g4.stack }) ]
  let emptyPromptInvalid := !gEmptyPromptBatch.preBatchLegendSnapshotValid
  let item1bOk :=
    legBears.size == 2 &&
    gLegAfterP2.pending == .chooseLegend p0 bear.name legBears &&
    gLegAfterP2.preBatchLegendSnapshotValid &&
    openBatchFallbackValid &&
    emptyPromptInvalid
  mustHold "1b.preBatchLegendSnapshotValid" item1bOk &&
  mustHold "1.replay" (replayOk #[gLegAfterP2]) &&
  mustHold "1.replay" (replayOk #[gStashedLegendBatch])

#guard
  let p3LandDef : CardDef := { name := "P44i1 Forest", types := #[.land], activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])] }
  -- 1c. Explicit control-flow owner (`TaskFrame.isControlOwner` / `hasControlOwner` / `queuedPriorityRecipient?`),
  --     `finishResolutionChoice` & `finishAndGrantPriority` respecting existing `.driver (.receivePriority _)`,
  --     and `.driver .finishResolution` (non-owner) receiving explicit bottom `.driver (.receivePriority p3)`:
  let gExplicitTail :=
    g4.changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.gainLife p0 1 (some testCause))) ]
  let gExplicitTailDrained := gExplicitTail.finishAndGrantPriority p0
  let ensurePreservesExplicit :=
    gExplicitTail.hasControlOwner &&
    gExplicitTail.queuedPriorityRecipient? == some p3 &&
    (gExplicitTailDrained.player p0).life == (g4.player p0).life + 1 &&
    gExplicitTailDrained.priority == p3
  let gFraAlready :=
    (g4.changes #[.pushContinuationFrame {}, .pushTask (.driver (.receivePriority p3))]).finishResolutionChoice
  let gExplicitOuterThroughFrc :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.driver .finishResolution) ]
  let explicitThroughFrcDetected :=
    gExplicitOuterThroughFrc.hasControlOwner &&
    gExplicitOuterThroughFrc.queuedPriorityRecipient? == some p2
  let gExplicitDrained := gExplicitOuterThroughFrc.finishAndGrantPriority p3
  let gImplicitWithStale :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 0 (some testCause))),
      .pushTask (.driver .finishResolution) ]
  let implicitDetected :=
    !gImplicitWithStale.hasControlOwner &&
    gImplicitWithStale.queuedPriorityRecipient?.isNone
  let gStampedOverStale := gImplicitWithStale.finishAndGrantPriority p3
  let gManaStale0 :=
    (addPermanent g4 p3LandDef p3 p3).changes #[
      .priority p3,
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution) ]
  let p3LandId := (gManaStale0.permanentsOf p3)[0]!.id
  let gManaStamped := mustApply gManaStale0 p3 (.tapForMana p3LandId (.colored .green))
  let item1cOk :=
    ensurePreservesExplicit &&
    gFraAlready.priority == p3 &&
    explicitThroughFrcDetected &&
    gExplicitDrained.priority == p2 &&
    implicitDetected &&
    gStampedOverStale.priority == p3 &&
    (gStampedOverStale.events.any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p3)))) &&
    gManaStamped.priority == p3 &&
    (gManaStamped.events.any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p3))))
  mustHold "1c.priorityContinuationGuards" item1cOk &&
  mustHold "1.replay" (replayOk #[gFraAlready]) &&
  mustHold "1.replay" (replayOk #[gExplicitDrained]) &&
  mustHold "1.replay" (replayOk #[gStampedOverStale]) &&
  mustHold "1.replay" (replayOk #[gManaStamped])

end Part10G9

end Phase44Item1EventAlignment

end Mtg.Engine.EventTests
