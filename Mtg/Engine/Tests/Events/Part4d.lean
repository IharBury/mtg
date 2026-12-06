import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 24 Item 3 Event Alignment Tests -/
section Phase24Item3EventAlignment

def opp24i3 : PlayerId := ⟨1⟩

def startThreePlayer24i3 : Game :=
  match Start.start {
    seats := #[
      { name := "P0", deck := testRedDeck },
      { name := "P1", deck := testRedDeck },
      { name := "P2", deck := testRedDeck }
    ]
    startingPlayer := some 0
    seed := 24
  } with
  | .ok g => keepOpeningHands g 16
  | .error e => panic! e

-- 1. CR 614.12 general-subset counter modifiers exclude the entering permanent itself (`o.id != ent.id`).
#guard
  -- 1a. Doc Samson (`.extraCounterOnPermanents`) entering with +1/+1 counters does not modify its own
  --     counters on entry, while a subsequent permanent entering afterward gets +1 counter:
  let samsonEnteringDef : CardDef := {
    bear with
    name := "P24i3 Doc Samson"
    staticAbilities := #[.entersWithPlusOneCounters 2, .extraCounterOnPermanents]
  }
  let followerDef : CardDef := {
    bear with
    name := "P24i3 Follower"
    staticAbilities := #[.entersWithPlusOneCounters 1]
  }
  let gSam0 :=
    insertObject (insertObject miniAfterDraw samsonEnteringDef me (.hand me)) followerDef me (.hand me)
  let samCardId := ((gSam0.player me).hand.filter (fun id => (gSam0.object! id).name == samsonEnteringDef.name))[0]!
  let folCardId := ((gSam0.player me).hand.filter (fun id => (gSam0.object! id).name == followerDef.name))[0]!
  let cSam : EventCause := .oneShotEffect (some ⟨24301⟩) none (some me)
  let (gSam1, samPermId) := gSam0.putOntoBattlefield samCardId me (cause := some cSam)
  let (gSam2, folPermId) := gSam1.putOntoBattlefield folCardId me (cause := some cSam)
  let samsonSelfExcludedOk :=
    (gSam1.object! samPermId).status.plusOnePlusOne == 2 &&
    (gSam2.object! folPermId).status.plusOnePlusOne == 2

  -- 1b. The Golden Gear (`.fra .extraPlusOneCounter`) entering as a creature with +1/+1 counters
  --     does not modify its own counters on entry, while a subsequent creature entering afterward gets +1:
  let gearEnteringDef : CardDef := {
    bear with
    name := "P24i3 Golden Gear Creature"
    types := #[.artifact, .creature]
    staticAbilities := #[.entersWithPlusOneCounters 2, .extraPlusOneCounter]
  }
  let gGear0 :=
    insertObject (insertObject miniAfterDraw gearEnteringDef me (.hand me)) followerDef me (.hand me)
  let gearCardId := ((gGear0.player me).hand.filter (fun id => (gGear0.object! id).name == gearEnteringDef.name))[0]!
  let gearFolId := ((gGear0.player me).hand.filter (fun id => (gGear0.object! id).name == followerDef.name))[0]!
  let cGear : EventCause := .oneShotEffect (some ⟨24302⟩) none (some me)
  let (gGear1, gearPermId) := gGear0.putOntoBattlefield gearCardId me (cause := some cGear)
  let (gGear2, gearFolPermId) := gGear1.putOntoBattlefield gearFolId me (cause := some cGear)
  let gearSelfExcludedOk :=
    (gGear1.object! gearPermId).status.plusOnePlusOne == 2 &&
    (gGear2.object! gearFolPermId).status.plusOnePlusOne == 2

  mustHold "1a.samsonSelfExcludedOk" samsonSelfExcludedOk &&
  mustHold "1b.gearSelfExcludedOk" gearSelfExcludedOk &&
  mustHold "1.replay" (replayOk #[gSam1, gSam2, gGear1, gGear2])

-- 2. Wildcard `.modifyCountersPut` (`counterKind := none`) stamps `counterKind := some kind` per
--    `CounterKind` so multi-kind ETB counter bags modify every counter kind and resolve both
--    unstamped and stamped `ReplacementId` preferences/actions without stalling.
#guard
  let multiCounterDef : CardDef := {
    bear with
    name := "P24i3 Multi-Counter Bear"
    staticAbilities := #[.entersWithPlusOneCounters 1, .entersWithShield 1]
  }
  -- 2a. Single wildcard `.modifyCountersPut` (`+1`) modifies both `.plusOnePlusOne` and `.shield`:
  let gW0 := insertObject miniAfterDraw multiCounterDef me (.hand me)
  let wCardId := ((gW0.player me).hand.filter (fun id => (gW0.object! id).name == multiCounterDef.name))[0]!
  let idWildSingle : ReplacementId := { kind := .extraCounterOnPermanents }
  let specWildSingle : ReplacementSpec := {
    id := idWildSingle
    source := none
    controller := some me
    affectedPlayer := me
    kind := .modifyCountersPut none none 1 1
  }
  let cWild : EventCause := .oneShotEffect (some ⟨24303⟩) none (some me)
  let gW1 := gW0.createEffect (.replacement specWildSingle) (cause := some cWild)
  let (gW2, wPermId) := gW1.putOntoBattlefield wCardId me (cause := some cWild)
  let singleWildcardMultiKindOk :=
    (gW2.object! wPermId).status.plusOnePlusOne == 2 &&
    (gW2.object! wPermId).status.shield == 2

  -- 2b. Competing non-commuting wildcard `.modifyCountersPut` (`+1` vs `*2`) prompt once per
  --     `CounterKind` with `counterKind`-stamped choices, accept unstamped and stamped
  --     `Action.chooseReplacement` IDs, and honor pre-supplied unstamped `replacementOrder`:
  let gWC0 := insertObject miniAfterDraw bear me (.hand me)
  let wcCardId := ((gWC0.player me).hand.filter (fun id => (gWC0.object! id).name == bear.name))[0]!
  let idWildAdd : ReplacementId := { kind := .extraCounterOnPermanents, player := some me }
  let idWildMul : ReplacementId := { kind := .extraPlusOneCounter, player := some me }
  let specWildAdd : ReplacementSpec := {
    id := idWildAdd, source := none, controller := some me, affectedPlayer := me,
    kind := .modifyCountersPut none none 1 1
  }
  let specWildMul : ReplacementSpec := {
    id := idWildMul, source := none, controller := some me, affectedPlayer := me,
    kind := .modifyCountersPut none none 0 2
  }
  let cWildComp : EventCause := .oneShotEffect (some ⟨24304⟩) none (some me)
  let gWC1 :=
    (gWC0.createEffect (.replacement specWildAdd) (cause := some cWildComp)).createEffect
      (.replacement specWildMul) (cause := some cWildComp)
  let (gWCPaused1, _) :=
    gWC1.putOntoBattlefield wcCardId me
      (extraEntersWith := #[(.plusOnePlusOne, 2), (.shield, 3)]) (cause := some cWildComp)
  let plusAddStamped : ReplacementId := { idWildAdd with counterKind := some .plusOnePlusOne }
  let plusMulStamped : ReplacementId := { idWildMul with counterKind := some .plusOnePlusOne }
  let shdAddStamped : ReplacementId := { idWildAdd with counterKind := some .shield }
  let shdMulStamped : ReplacementId := { idWildMul with counterKind := some .shield }
  -- Answer first kind (`.plusOnePlusOne`) with UNSTAMPED `idWildAdd`: (2 + 1) * 2 = 6
  let gWCPaused2 := mustApply gWCPaused1 me (.chooseReplacement idWildAdd)
  -- Answer second kind (`.shield`) with STAMPED `shdMulStamped`: (3 * 2) + 1 = 7
  let gWCDone := mustApply gWCPaused2 me (.chooseReplacement shdMulStamped)
  let wcEntered := (gWCDone.battlefield.filter (·.name == bear.name))[0]!
  -- Pre-supplied unstamped `replacementOrder #[idWildAdd]` resolves `.plusOnePlusOne` to 6 without prompting on `.plusOnePlusOne`:
  let gWCPre := gWC1.change (.replacementOrder #[idWildAdd])
  let (gWCPreAfter, _) :=
    gWCPre.putOntoBattlefield wcCardId me
      (extraEntersWith := #[(.plusOnePlusOne, 2), (.shield, 3)]) (cause := some cWildComp)
  let competingWildcardOk :=
    gWCPaused1.pending == .chooseReplacement me #[plusAddStamped, plusMulStamped] &&
    gWCPaused2.pending == .chooseReplacement me #[shdAddStamped, shdMulStamped] &&
    gWCDone.pending == .none &&
    wcEntered.status.plusOnePlusOne == 6 &&
    wcEntered.status.shield == 7 &&
    gWCPreAfter.pending == .chooseReplacement me #[shdAddStamped, shdMulStamped]

  mustHold "2a.singleWildcardMultiKindOk" singleWildcardMultiKindOk &&
  mustHold "2b.competingWildcardOk" competingWildcardOk &&
  mustHold "2.replay" (replayOk #[gW2, gWCPaused1, gWCPaused2, gWCDone, gWCPreAfter])

-- 3. CR 616.1a–e tier placement for printed ETB & Flashback `.exileInsteadOfStackLeave`,
--    ordering after `616.1b–d`, and already-tapped `entersTappedUnless*` prompts.
namespace Part4G30

#guard
  let dummyOid : ObjectId := ⟨9001⟩
  -- 3a. Printed ETB `ReplacementKind`s and `.exileInsteadOfStackLeave` have tier `.other` (`616.1e`):
  let tierCheckOk :=
    (ReplacementKind.entersTappedSelf dummyOid).tier == .other &&
    (ReplacementKind.entersUntappedPayLife dummyOid 2).tier == .other &&
    (ReplacementKind.entersTappedDeclinePayLife dummyOid).tier == .other &&
    (ReplacementKind.entersUntappedBehold dummyOid dummyOid .villain).tier == .other &&
    (ReplacementKind.entersTappedDeclineBehold dummyOid).tier == .other &&
    (ReplacementKind.asEntersChooseColor dummyOid .red).tier == .other &&
    (ReplacementKind.asEntersChooseCreatureType dummyOid .elf).tier == .other &&
    (ReplacementKind.asEntersChooseOdd dummyOid true).tier == .other &&
    (ReplacementKind.asEntersChooseCardName dummyOid "Bear").tier == .other &&
    (ReplacementKind.asEntersChooseCardType dummyOid .creature).tier == .other &&
    (ReplacementKind.asEntersChooseAnchor dummyOid "Mardu").tier == .other &&
    (ReplacementKind.entersWithCountersSelf dummyOid .plusOnePlusOne 1).tier == .other &&
    (ReplacementKind.exileInsteadOfStackLeave (some dummyOid)).tier == .other &&
    (ReplacementKind.entersUnderControl none me).tier == .control &&
    (ReplacementKind.entersAsCopy none bear).tier == .copy &&
    (ReplacementKind.entersAsCopyCreatureUntilEot dummyOid dummyOid).tier == .copy &&
    (ReplacementKind.declineEntersAsCopy dummyOid).tier == .copy &&
    (ReplacementKind.entersBackFaceUp none).tier == .backFaceUp
  mustHold "3a.tierCheckOk" tierCheckOk

#guard
  -- 3b. `616.1c` Cursed Mirror (`asEntersMayCopyCreatureHasteUntilEot`) prompts copy BEFORE
  --     `616.1e` `asEntersChooseColor`, and an external `616.1c` `.entersAsCopy` overrides a
  --     printed shockland BEFORE `616.1e` runs:
  let colorCreatureDef : CardDef := {
    bear with
    name := "P24i3 Color Bear"
    staticAbilities := #[.entersTappedChooseColor]
  }
  let mirrorDef : CardDef := {
    name := "P24i3 Cursed Mirror"
    types := #[.artifact]
    staticAbilities := #[.asEntersMayCopyCreatureHasteUntilEot]
  }
  let shockDef : CardDef := {
    name := "P24i3 Shockland"
    types := #[.land]
    staticAbilities := #[.entersTappedUnlessPayLife 2]
  }
  let gMir0 :=
    insertObject (addPermanent miniAfterDraw colorCreatureDef me me) mirrorDef me (.hand me)
  let colorCreatureId := (gMir0.battlefield.filter (·.name == colorCreatureDef.name))[0]!.id
  let mirCardId := ((gMir0.player me).hand.filter (fun id => (gMir0.object! id).name == mirrorDef.name))[0]!
  let mirCandId : ObjectId := ⟨gMir0.nextObjectId⟩
  let cMir : EventCause := .oneShotEffect (some ⟨24305⟩) none (some me)
  let (gMirStep1, _) := gMir0.putOntoBattlefield mirCardId me (cause := some cMir)
  let idCopyCreature : ReplacementId := {
    kind := .entersAsCopyCreatureUntilEot colorCreatureId, object := some mirCandId, player := some me
  }
  let idDeclineCopy : ReplacementId := {
    kind := .declineEntersAsCopy, object := some mirCandId, player := some me
  }
  let gMirStep2 := mustApply gMirStep1 me (.chooseReplacement idCopyCreature)
  let idChooseBlue : ReplacementId := {
    kind := .asEntersChooseColor .blue, object := some mirCandId, player := some me
  }
  let gMirDone := mustApply gMirStep2 me (.chooseReplacement idChooseBlue)
  let gShk0 := insertObject miniAfterDraw shockDef me (.hand me)
  let shkCardId := ((gShk0.player me).hand.filter (fun id => (gShk0.object! id).name == shockDef.name))[0]!
  let specExtCopy : ReplacementSpec := {
    id := { kind := .entersAsCopy }, source := none, controller := some me, affectedPlayer := me,
    kind := .entersAsCopy none bear
  }
  let gShk1 := gShk0.createEffect (.replacement specExtCopy) (cause := some cMir)
  let (gShk2, shkPermId) := gShk1.putOntoBattlefield shkCardId me (cause := some cMir)
  let tierBefore616eOk :=
    gMirStep1.pending == .chooseReplacement me #[idCopyCreature, idDeclineCopy] &&
    (match gMirStep2.pending with
     | .chooseReplacement p choices => p == me && choices.contains idChooseBlue
     | _ => false) &&
    gMirDone.pending == .none &&
    (gMirDone.object! mirCandId).status.chosenColor == some .blue &&
    gShk2.pending == .none &&
    (gShk2.object! shkPermId).name == bear.name &&
    (gShk2.player me).life == (gShk1.player me).life
  mustHold "3b.tierBefore616eOk" tierBefore616eOk &&
  mustHold "3.replay" (replayOk #[gMirStep1]) &&
  mustHold "3.replay" (replayOk #[gMirStep2]) &&
  mustHold "3.replay" (replayOk #[gMirDone]) &&
  mustHold "3.replay" (replayOk #[gShk2])

#guard
  -- 3c. Flashback's `.exileInsteadOfStackLeave` competes in `616.1e` alongside another `616.1e`
  --     stack-to-graveyard exile replacement (`createsWolf := true`) rather than preempting in `616.1a`:
  let fbSpellDef : CardDef := {
    name := "P24i3 Flashback Sorcery"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    keywords := #[.flashback (CostSpec.ofGeneric 1)]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gFb0 :=
    (addPermanent (insertObject miniAfterDraw fbSpellDef me (.graveyard me)) bear opp24i3 opp24i3).addMana me .colorless 1
  let fbCardId := ((gFb0.player me).graveyard.filter (fun id => (gFb0.object! id).name == fbSpellDef.name))[0]!
  let wolfSrcId := (gFb0.battlefield.filter (·.name == bear.name))[0]!.id
  let idWolfExile : ReplacementId := { kind := .exileOppDeath, object := some wolfSrcId }
  let specWolfExile : ReplacementSpec := {
    id := idWolfExile
    source := some wolfSrcId
    controller := some opp24i3
    affectedPlayer := me
    kind := .exileInsteadOfGraveyard none true
  }
  let cFb : EventCause := .oneShotEffect (some ⟨24306⟩) none (some me)
  let gFb1 := gFb0.createEffect (.replacement specWolfExile) (cause := some cFb)
  let gFbProp := mustApply gFb1 me (.cast fbCardId)
  let gFbCast := mustApply gFbProp me .pay
  let stackSpellId := (gFbCast.objects.filter (fun o => o.name == fbSpellDef.name && o.zone == .stack))[0]!.id
  let idFbExile : ReplacementId := { kind := .flashbackExile, object := some stackSpellId }
  let (gFbPaused, _) := gFbCast.move stackSpellId (.graveyard me) none (cause := some cFb)
  let gFbChoseWolf := mustApply gFbPaused me (.chooseReplacement idWolfExile)
  let gFbChoseFb := mustApply gFbPaused me (.chooseReplacement idFbExile)
  let movedWolfCauseOk :=
    (gFbChoseWolf.events.extract gFbPaused.events.size gFbChoseWolf.events.size).any (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause? == some (.replaced idWolfExile cFb)
      | _ => false)
  let movedFbCauseOk :=
    (gFbChoseFb.events.extract gFbPaused.events.size gFbChoseFb.events.size).any (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause? == some (.replaced idFbExile cFb)
      | _ => false)
  let flashbackTier616eOk :=
    gFbPaused.pending == .chooseReplacement me #[idFbExile, idWolfExile] &&
    gFbChoseWolf.objects.any (fun o => o.zone == .exile && o.name == fbSpellDef.name) &&
    movedWolfCauseOk &&
    gFbChoseFb.objects.any (fun o => o.zone == .exile && o.name == fbSpellDef.name) &&
    movedFbCauseOk
  mustHold "3c.flashbackTier616eOk" flashbackTier616eOk &&
  mustHold "3.replay" (replayOk #[gFbPaused]) &&
  mustHold "3.replay" (replayOk #[gFbChoseWolf]) &&
  mustHold "3.replay" (replayOk #[gFbChoseFb])

#guard
  -- 3d. *The Black Gate* (`entersTappedUnlessPayLife`) and *Theorist's Sanctum*
  --     (`entersTappedUnlessBehold`) entering ALREADY tapped (`tapped := true`) still prompt at `616.1e`:
  let blackGateDef : CardDef := {
    name := "P24i3 Black Gate"
    types := #[.land]
    staticAbilities := #[.entersTappedUnlessPayLife 3]
  }
  let sanctumDef : CardDef := {
    name := "P24i3 Theorist's Sanctum"
    types := #[.land]
    staticAbilities := #[.entersTappedUnlessBehold .villain]
  }
  let villainDef : CardDef := {
    bear with
    name := "P24i3 Villain"
    subtypes := #[.villain]
  }
  let gTap0 :=
    insertObject
      (insertObject (addPermanent miniAfterDraw villainDef me me) blackGateDef me (.hand me))
      sanctumDef me (.hand me)
  let vilId := (gTap0.battlefield.filter (·.name == villainDef.name))[0]!.id
  let bgCardId := ((gTap0.player me).hand.filter (fun id => (gTap0.object! id).name == blackGateDef.name))[0]!
  let snCardId := ((gTap0.player me).hand.filter (fun id => (gTap0.object! id).name == sanctumDef.name))[0]!
  let cTap : EventCause := .oneShotEffect (some ⟨24307⟩) none (some me)
  let bgCandId : ObjectId := ⟨gTap0.nextObjectId⟩
  let (gBgPaused, _) := gTap0.putOntoBattlefield bgCardId me (tapped := true) (cause := some cTap)
  let idBgPay : ReplacementId := { kind := .entersUntappedPayLife 3, object := some bgCandId, player := some me }
  let idBgDec : ReplacementId := { kind := .entersTappedDeclinePayLife, object := some bgCandId, player := some me }
  let gBgPaid := mustApply gBgPaused me (.chooseReplacement idBgPay)
  let snCandId : ObjectId := ⟨gTap0.nextObjectId⟩
  let (gSnPaused, _) := gTap0.putOntoBattlefield snCardId me (tapped := true) (cause := some cTap)
  let idSnBehold : ReplacementId := { kind := .entersUntappedBehold vilId .villain, object := some snCandId, player := some me }
  let idSnDec : ReplacementId := { kind := .entersTappedDeclineBehold, object := some snCandId, player := some me }
  let gSnBeheld := mustApply gSnPaused me (.chooseReplacement idSnBehold)
  let alreadyTappedPromptsOk :=
    gBgPaused.pending == .chooseReplacement me #[idBgPay, idBgDec] &&
    (gBgPaid.player me).life + 3 == (gTap0.player me).life &&
    (gBgPaid.object! bgCandId).status.tapped &&
    gSnPaused.pending == .chooseReplacement me #[idSnBehold, idSnDec] &&
    (gSnBeheld.beheldQualities me).contains .villain &&
    (gSnBeheld.object! snCandId).status.tapped
  mustHold "3d.alreadyTappedPromptsOk" alreadyTappedPromptsOk &&
  mustHold "3.replay" (replayOk #[gBgPaused]) &&
  mustHold "3.replay" (replayOk #[gBgPaid]) &&
  mustHold "3.replay" (replayOk #[gSnPaused]) &&
  mustHold "3.replay" (replayOk #[gSnBeheld])

end Part4G30

-- 4. CR 616.1 unified multi-token replacement batching (`copyNontokenCreaturesYouControl`,
--    `.copyEachCreatureOfTargetPlayer`, `createAndMarkTokensAttacking` / `commitEnteringAttackItems`)
--    and `.createExtraTokenWithFood` rider propagation (`attacking`, `attackingTarget`,
--    `extraCounters`, `recentTokenIds`, and CR 508.4a noncreature suppression).
namespace Part4G31

private def dragonTokDef : CardDef := { bear with name := "P24i3 Dragon Token", isToken := true }

private def cTok : EventCause := .oneShotEffect (some ⟨24308⟩) none (some me)

private def idAsDragon : ReplacementId := { kind := .artifactTokensBecome, player := some me }

private def specAsDragon : ReplacementSpec := {
  id := idAsDragon, source := none, controller := some me, affectedPlayer := me,
  kind := .artifactTokensBecome me dragonTokDef
}

private def bonusBearTokDef : CardDef := { bear with name := "P24i3 Bonus Bear", isToken := true }

private def idExtraBear : ReplacementId := { kind := .foodAlsoCreatesTreasure, player := some me }

private def specExtraBear : ReplacementSpec := {
  id := idExtraBear, source := none, controller := some me, affectedPlayer := me,
  kind := .createExtraTokenWithFood me bonusBearTokDef
}

private def afterDrawCombat := miniAfterDraw.beginStep .beginningOfCombat

#guard
  let tinBearDef : CardDef := { bear with name := "P24i3 Tin Bear", types := #[.artifact, .creature] }
  let tinHeroDef : CardDef := { hero with name := "P24i3 Tin Hero", types := #[.artifact, .creature] }
  let golemTokDef : CardDef := { hero with name := "P24i3 Golem Token", isToken := true }
  -- 4a. Multi-creature copy (`copyNontokenCreaturesYouControl` and `.copyEachCreatureOfTargetPlayer`)
  --     evaluates competing token replacements ONCE across all copied creatures:
  let gCopy0 := addPermanent (addPermanent miniAfterDraw tinBearDef me me) tinHeroDef me me
  let idAsGolem : ReplacementId := { kind := .artifactTokensBecomeDragons, player := some me }
  let specAsGolem : ReplacementSpec := {
    id := idAsGolem, source := none, controller := some me, affectedPlayer := me,
    kind := .artifactTokensBecome me golemTokDef
  }
  let gCopy1 :=
    (gCopy0.createEffect (.replacement specAsDragon) (cause := some cTok)).createEffect
      (.replacement specAsGolem) (cause := some cTok)
  let gYouPaused := gCopy1.applyEffect me Effect.copyNontokenCreaturesYouControl #[]
  let gYouDone := mustApply gYouPaused me (.chooseReplacement idAsDragon)
  let gEachPaused := gCopy1.applyEffect me Effect.copyEachCreatureOfTargetPlayer #[.player me]
  let gEachDone := mustApply gEachPaused me (.chooseReplacement idAsGolem)
  let multiCopySingleChoiceOk :=
    gYouPaused.pending == .chooseReplacement me #[idAsDragon, idAsGolem] &&
    gYouDone.pending == .none &&
    (gYouDone.battlefield.filter (·.name == dragonTokDef.name)).size == 2 &&
    gEachPaused.pending == .chooseReplacement me #[idAsDragon, idAsGolem] &&
    gEachDone.pending == .none &&
    (gEachDone.battlefield.filter (·.name == golemTokDef.name)).size == 2
  -- 4b. `createAndMarkTokensAttacking` -> `commitEnteringAttackItems` in a 3-player game runs
  --     competing token replacements (`specExtraCreature` vs `specAsDragon` on `.food`) ONCE before
  --     attack-target selection, prompts attack targets for each resulting creature token, and commits
  --     both in a single batch without double-applying token replacements:
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let gAtk3p0 :=
    ((startThreePlayer24i3.beginStep .beginningOfCombat).createEffect (.replacement specExtraBear) (cause := some cTok)).createEffect
      (.replacement specAsDragon) (cause := some cTok)
  let gAtkRepPaused := gAtk3p0.createAndMarkTokensAttacking me .food 1 false true (cause := some cTok)
  -- Choosing `idExtraBear` first turns 1 Food into (Food + Bonus Bear) -> (Dragon Token + Bonus Bear):
  let gAtkChoose1 := mustApply gAtkRepPaused me (.chooseReplacement idExtraBear)
  let gAtkChoose2 := mustApply gAtkChoose1 me (.chooseMode 0)
  let gAtkDone := mustApply gAtkChoose2 me (.chooseMode 1)
  let createdDragons := gAtkDone.battlefield.filter (·.name == dragonTokDef.name)
  let createdBonusBears := gAtkDone.battlefield.filter (·.name == bonusBearTokDef.name)
  let atkCreatedEvts := (gAtkDone.events.extract gAtk3p0.events.size gAtkDone.events.size).filter (fun e =>
    match e.change with | .rules (.zone (.created ..)) => true | _ => false)
  let recordedBothRecent := (gAtkDone.events.extract gAtk3p0.events.size gAtkDone.events.size).any (fun e =>
    match e.change with
    | .engine (.continuation (.recentTokenIds ids)) =>
      createdDragons.size == 1 && createdBonusBears.size == 1 &&
      ids.contains createdDragons[0]!.id && ids.contains createdBonusBears[0]!.id
    | _ => false)
  let enteringAttackUnifiedOk :=
    gAtkRepPaused.pending == .chooseReplacement me #[idExtraBear, idAsDragon] &&
    (match gAtkChoose1.pending with | .resolutionChoice p (.chooseEnteringAttackTarget ..) => p == me | _ => false) &&
    (match gAtkChoose2.pending with | .resolutionChoice p (.chooseEnteringAttackTarget ..) => p == me | _ => false) &&
    gAtkChoose1.log.any (·.contains "chooses what P24i3 Dragon Token enters attacking") &&
    !gAtkChoose1.log.any (·.contains "chooses what Food enters attacking") &&
    gAtkChoose2.log.any (·.contains "chooses P1 for P24i3 Dragon Token to attack") &&
    gAtkChoose2.log.any (·.contains "chooses what P24i3 Bonus Bear enters attacking") &&
    gAtkDone.pending == .none &&
    gAtkDone.log.any (·.contains "creates an attacking P24i3 Dragon Token token and an attacking P24i3 Bonus Bear token") &&
    !gAtkDone.log.any (·.contains "Spirit") &&
    createdDragons.size == 1 &&
    createdBonusBears.size == 1 &&
    atkCreatedEvts.size == 2 &&
    atkCreatedEvts[0]!.batch.isSome &&
    atkCreatedEvts[0]!.batch == atkCreatedEvts[1]!.batch &&
    createdDragons[0]!.status.attacking &&
    createdDragons[0]!.status.attackingTarget == some (.player p1) &&
    createdBonusBears[0]!.status.attacking &&
    createdBonusBears[0]!.status.attackingTarget == some (.player p2) &&
    recordedBothRecent
  mustHold "4a.multiCopySingleChoiceOk" multiCopySingleChoiceOk &&
  mustHold "4.replay" (replayOk #[gYouPaused]) &&
  mustHold "4.replay" (replayOk #[gYouDone]) &&
  mustHold "4.replay" (replayOk #[gEachPaused]) &&
  mustHold "4.replay" (replayOk #[gEachDone]) &&
  mustHold "4b.enteringAttackUnifiedOk" enteringAttackUnifiedOk &&
  mustHold "4.replay" (replayOk #[gAtkRepPaused]) &&
  mustHold "4.replay" (replayOk #[gAtkChoose1]) &&
  mustHold "4.replay" (replayOk #[gAtkChoose2]) &&
  mustHold "4.replay" (replayOk #[gAtkDone])

#guard
  -- 4c. `.createExtraTokenWithFood` propagates `attacking`, `attackingTarget`, `extraCounters`, and
  --     `recentTokenIds` to creature bonus tokens, while CR 508.4a suppresses `attacking` /
  --     `attackingTarget` (and 3-player attack-target prompts) on noncreature `treasureToken` bonuses:
  let creatureFoodDef : CardDef := {
    foodToken with
    name := "P24i3 Gingerbread Food"
    types := #[.artifact, .creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let bilboDef : CardDef := { bear with name := "P24i3 Bilbo", staticAbilities := #[.foodAlsoCreatesTreasure] }
  let gRiderCreature0 :=
    (afterDrawCombat.createEffect (.replacement specExtraBear) (cause := some cTok)).change
      (.pushContinuationFrame {})
  let (gRiderCreature1, primaryFoodObj) :=
    gRiderCreature0.createToken me creatureFoodDef
      (tapped := true) (attacking := true) (attackingTarget := some (.player opp24i3))
      (extraCounters := #[(.shield, 1)]) (recordRecent := true) (cause := some cTok)
  let bonusBearObj := (gRiderCreature1.battlefield.filter (·.name == bonusBearTokDef.name))[0]!
  let gRiderTreasure0 := addPermanent (startThreePlayer24i3.beginStep .beginningOfCombat) bilboDef me me
  let gRiderTreasureAtk := gRiderTreasure0.createAndMarkTokensAttacking me .food 1 true true (cause := some cTok)
  let (gRiderTreasure1, _) :=
    ((addPermanent afterDrawCombat bilboDef me me).change (.pushContinuationFrame {})).createToken me creatureFoodDef
      (tapped := true) (attacking := true) (attackingTarget := some (.player opp24i3))
      (extraCounters := #[(.shield, 1)]) (recordRecent := true) (cause := some cTok)
  let bonusTreasureObj := (gRiderTreasure1.battlefield.filter (·.name == treasureToken.name))[0]!
  let foodRiderPropagationOk :=
    primaryFoodObj.name == creatureFoodDef.name &&
    bonusBearObj.status.tapped &&
    bonusBearObj.status.attacking &&
    bonusBearObj.status.attackingTarget == some (.player opp24i3) &&
    bonusBearObj.status.shield == 1 &&
    gRiderCreature1.recentTokenIds.size == 2 &&
    gRiderCreature1.recentTokenIds.contains primaryFoodObj.id &&
    gRiderCreature1.recentTokenIds.contains bonusBearObj.id &&
    -- Noncreature Food + noncreature Treasure in 3p `createAndMarkTokensAttacking` opens NO attack-target prompt
    -- and logs the actual tapped Food + tapped Treasure tokens rather than Spirit tokens:
    gRiderTreasureAtk.pending == .none &&
    gRiderTreasureAtk.log.any (·.contains "creates a tapped Food token and a tapped Treasure token") &&
    !gRiderTreasureAtk.log.any (·.contains "Spirit") &&
    (gRiderTreasureAtk.battlefield.filter (·.name == treasureToken.name)).all (fun o => !o.status.attacking && o.status.attackingTarget.isNone) &&
    bonusTreasureObj.status.tapped &&
    !bonusTreasureObj.status.attacking &&
    bonusTreasureObj.status.attackingTarget.isNone &&
    bonusTreasureObj.status.shield == 1 &&
    gRiderTreasure1.recentTokenIds.contains bonusTreasureObj.id
  mustHold "4c.foodRiderPropagationOk" foodRiderPropagationOk &&
  mustHold "4.replay" (replayOk #[gRiderCreature1]) &&
  mustHold "4.replay" (replayOk #[gRiderTreasureAtk]) &&
  mustHold "4.replay" (replayOk #[gRiderTreasure1])

#guard
  -- 4d. Standard Andúril 2-Spirit creation, unstaged fallback, and ETB replacement-pause continuation
  --     all log the actual created token summary via `logCreatedTokensSummary`:
  let gSpiritStd := afterDrawCombat.createAndMarkTokensAttacking me .spirit 2 true true (cause := some cTok)
  let prismDragonTokDef : CardDef := {
    bear with
    name := "P24i3 Prism Dragon"
    types := #[.artifact, .creature]
    staticAbilities := #[.entersTappedChooseColor]
    isToken := true
  }
  let specAsPrismDragon : ReplacementSpec := {
    id := idAsDragon, source := none, controller := some me, affectedPlayer := me,
    kind := .artifactTokensBecome me prismDragonTokDef
  }
  let gPrism0 := afterDrawCombat.createEffect (.replacement specAsPrismDragon) (cause := some cTok)
  let prismCandId : ObjectId := ⟨gPrism0.nextObjectId⟩
  let gPrismPaused := gPrism0.createAndMarkTokensAttacking me .food 1 false true (cause := some cTok)
  let idPrismRed : ReplacementId := {
    kind := .asEntersChooseColor .red, object := some prismCandId, player := some me
  }
  let gPrismDone := mustApply gPrismPaused me (.chooseReplacement idPrismRed)
  let gUnstagedFallback :=
    (afterDrawCombat.createEffect (.replacement specAsDragon) (cause := some cTok)).promptEnteringAttackItems
      #[.token me Game.foodToken false #[.player opp24i3]] (cause := some cTok)
  let summaryLogsOk :=
    gSpiritStd.log.any (·.contains "creates two tapped and attacking Spirit tokens") &&
    (match gPrismPaused.pending with | .chooseReplacement q cs => q == me && cs.contains idPrismRed | _ => false) &&
    !gPrismPaused.log.any (·.contains "creates a tapped and attacking P24i3 Prism Dragon token") &&
    gPrismDone.pending == .none &&
    gPrismDone.log.any (·.contains "creates a tapped and attacking P24i3 Prism Dragon token") &&
    !gPrismDone.log.any (·.contains "Spirit") &&
    gUnstagedFallback.log.any (·.contains "creates an attacking P24i3 Dragon Token token") &&
    !gUnstagedFallback.log.any (·.contains "Spirit")
  mustHold "4d.summaryLogsOk" summaryLogsOk &&
  mustHold "4.replay" (replayOk #[gSpiritStd]) &&
  mustHold "4.replay" (replayOk #[gPrismPaused]) &&
  mustHold "4.replay" (replayOk #[gPrismDone]) &&
  mustHold "4.replay" (replayOk #[gUnstagedFallback])

end Part4G31

-- 5. CR 701.14a,c self-fight single `2 * power` event and mutual fight upfront power snapshots.
#guard
  -- 5a. Self-fight (`fightCreatures c c` on a 3/10 creature) deals ONE `2 * 3 = 6` damage event:
  --     `+2` noncombat damage yields `6 + 2 = 8` (not `(3 + 2) + (3 + 2) = 10`), and 1 shield counter
  --     prevents all 6 damage:
  let tough310Def : CardDef := { bear with name := "P24i3 Self Fighter", power := some (.fixed 3), toughness := some (.fixed 10) }
  let cFight : EventCause := .oneShotEffect (some ⟨24309⟩) none (some me)
  let gSelf0 := addPermanent miniAfterDraw tough310Def me me
  let sfObj := (gSelf0.battlefield.filter (·.name == tough310Def.name))[0]!
  let specPlus2 : ReplacementSpec := {
    id := { kind := .addNoncombatDamage, object := some sfObj.id }
    source := some sfObj.id
    controller := some me
    affectedPlayer := me
    kind := .addNoncombatDamage (some sfObj.id) 2
  }
  let gSelfPlus := gSelf0.createEffect (.replacement specPlus2) (cause := some cFight)
  let preEvCount := gSelfPlus.events.size
  let gSelfPlusAfter := gSelfPlus.fightCreatures (gSelfPlus.object! sfObj.id) (gSelfPlus.object! sfObj.id) (cause := some cFight)
  let dmgEvts := (gSelfPlusAfter.events.extract preEvCount gSelfPlusAfter.events.size).filter (fun e =>
    match e.change with | .rules (.damage (.dealt _)) => true | _ => false)
  let gSelfShield0 := gSelf0.recordPutCounters sfObj.id .shield 1 (some me) (cause := some cFight)
  let gSelfShieldAfter := gSelfShield0.fightCreatures (gSelfShield0.object! sfObj.id) (gSelfShield0.object! sfObj.id) (cause := some cFight)
  let selfFightOk :=
    dmgEvts.size == 1 &&
    (gSelfPlusAfter.object! sfObj.id).status.damage == 8 &&
    (gSelfShieldAfter.object! sfObj.id).status.shield == 0 &&
    (gSelfShieldAfter.object! sfObj.id).status.damage == 0

  -- 5b. Mutual fight snapshots both creatures' powers upfront (CR 701.14a): when `fighterA -> fighterB`
  --     pauses on `Pending.chooseReplacement` and `p1` concedes mid-pause (removing `p1`'s 7-card
  --     graveyard so `fighterB`'s `.powerPerFatGraveyard 2` drops live power from 4 to 2), `fighterB`
  --     still deals its upfront-snapshotted 4 damage to `fighterA`:
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let fighterADef : CardDef := { bear with name := "P24i3 Fighter A", power := some (.fixed 2), toughness := some (.fixed 6) }
  let fighterBDef : CardDef := {
    bear with
    name := "P24i3 Fighter B"
    power := some (.fixed 2)
    toughness := some (.fixed 10)
    staticAbilities := #[.powerPerFatGraveyard 2]
  }
  let gMut0 :=
    Id.run do
      let mut g := addPermanent (addPermanent startThreePlayer24i3 fighterADef me me) fighterBDef p2 p2
      for _ in [0:7] do
        g := insertObject g bear p1 (.graveyard p1)
      return g
  let fA := (gMut0.battlefield.filter (·.name == fighterADef.name))[0]!
  let fB := (gMut0.battlefield.filter (·.name == fighterBDef.name))[0]!
  let idAddF : ReplacementId := { kind := .addNoncombatDamage, object := some fA.id }
  let idMulF : ReplacementId := { kind := .multiplyDamage, object := some fA.id }
  let specAddF : ReplacementSpec := {
    id := idAddF, source := some fA.id, controller := some me, affectedPlayer := p2,
    kind := .addNoncombatDamage (some fA.id) 1
  }
  let specMulF : ReplacementSpec := {
    id := idMulF, source := some fA.id, controller := some me, affectedPlayer := p2,
    kind := .multiplyDamage (some fA.id) 2
  }
  let gMut1 :=
    (gMut0.createEffect (.replacement specAddF) (cause := some cFight)).createEffect
      (.replacement specMulF) (cause := some cFight)
  let powerBBefore := gMut1.power (gMut1.object! fB.id)
  let gMutPaused := gMut1.fightCreatures (gMut1.object! fA.id) (gMut1.object! fB.id) (cause := some cFight)
  let gMutConceded := mustApply gMutPaused p1 .concede
  let powerBAfterConcede := gMutConceded.power (gMutConceded.object! fB.id)
  let gMutDone := mustApply gMutConceded p2 (.chooseReplacement idAddF)
  let mutualFightSnapshotOk :=
    powerBBefore == 4 &&
    gMutPaused.pending == .chooseReplacement p2 #[idAddF, idMulF] &&
    powerBAfterConcede == 2 &&
    gMutDone.pending == .none &&
    (gMutDone.object! fB.id).status.damage == 6 &&
    (gMutDone.object! fA.id).status.damage == 4

  mustHold "5a.selfFightOk" selfFightOk &&
  mustHold "5b.mutualFightSnapshotOk" mutualFightSnapshotOk &&
  mustHold "5.replay" (replayOk #[gSelfPlusAfter, gSelfShieldAfter, gMutPaused, gMutConceded, gMutDone])

-- 6. CR 119.9 / 120.3f / 603.2c / 616.1 / 702.15b aggregated noncombat multi-recipient lifelink
--    (`dealDamageToPlayers`, `dealDamageToEachCreatureMatching`, `divideSevenDamageLoop`).
#guard
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let lifelinkerDef : CardDef := {
    bear with
    name := "P24i3 Lifelinker"
    keywords := #[Keyword.lifelink]
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.gainLife .you) { body := Instruction.putPlusOne .this 1 }]
  }
  let cLife : EventCause := .oneShotEffect (some ⟨24310⟩) none (some me)
  let countLifeGainEvents (g0 g1 : Game) : Nat :=
    (g1.events.extract g0.events.size g1.events.size).filter (fun e =>
      match e.change with | .rules (.life (.gained p _)) => p == me | _ => false) |>.size
  let youGainLifeQueued (g : Game) : Nat :=
    (g.waitingTriggers.filter (·.pattern == .gainLife .you)).size + g.stack.size

  -- 6a. `dealDamageToPlayers #[p1, p2]` with competing damage replacements pauses per player
  --     and emits ONE aggregated `LifeEvent.gained` (and ONE `.youGainLife` trigger) after both players take damage:
  let gDp0 := addPermanent startThreePlayer24i3 lifelinkerDef me me
  let llSrc := (gDp0.battlefield.filter (·.name == lifelinkerDef.name))[0]!
  let idAddP2 : ReplacementId := { kind := .addNoncombatDamage, player := some p2 }
  let idMulP2 : ReplacementId := { kind := .multiplyDamage, player := some p2 }
  let specAddP2 : ReplacementSpec := {
    id := idAddP2, source := some llSrc.id, controller := some me, affectedPlayer := p2,
    kind := .addNoncombatDamage (some llSrc.id) 1
  }
  let specMulP2 : ReplacementSpec := {
    id := idMulP2, source := some llSrc.id, controller := some me, affectedPlayer := p2,
    kind := .multiplyDamage (some llSrc.id) 2
  }
  let gDpSync := gDp0.dealDamageToPlayers #[p1, p2] 3 (source := some llSrc) (cause := some cLife)
  let gDpComp0 :=
    (gDp0.createEffect (.replacement specAddP2) (cause := some cLife)).createEffect
      (.replacement specMulP2) (cause := some cLife)
  let gDpPause1 := gDpComp0.dealDamageToPlayers #[p1, p2] 3 (source := some (gDpComp0.object! llSrc.id)) (cause := some cLife)
  let gDpPause2 := mustApply gDpPause1 p1 (.chooseReplacement idAddP2)
  let gDpCompDone := mustApply gDpPause2 p2 (.chooseReplacement idMulP2)
  let playersLifelinkOk :=
    (gDpSync.player me).life == (gDp0.player me).life + 6 &&
    countLifeGainEvents gDp0 gDpSync == 1 &&
    youGainLifeQueued gDpSync == 1 &&
    countLifeGainEvents gDpComp0 gDpPause2 == 0 &&
    (gDpCompDone.player me).life == (gDpComp0.player me).life + 15 &&
    countLifeGainEvents gDpComp0 gDpCompDone == 1 &&
    youGainLifeQueued gDpCompDone == 1

  -- 6b. `dealDamageToEachCreatureMatching` across 2 opponent creatures emits ONE `LifeEvent.gained`:
  let toughOppDef : CardDef := { bear with name := "P24i3 Tough Target", toughness := some (.fixed 5) }
  let gDc0 :=
    addPermanent (addPermanent (addPermanent miniAfterDraw lifelinkerDef me me) toughOppDef opp24i3 opp24i3)
      toughOppDef opp24i3 opp24i3
  let llSrc2 := (gDc0.battlefield.filter (·.name == lifelinkerDef.name))[0]!
  let gDcDone :=
    gDc0.applyEffect me
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))) 2 }
      #[] (sourceId := some llSrc2.id)
  let creaturesLifelinkOk :=
    (gDcDone.player me).life == (gDc0.player me).life + 4 &&
    countLifeGainEvents gDc0 gDcDone == 1 &&
    youGainLifeQueued gDcDone == 1

  -- 6c. Divided damage across 2 targets emits ONE `LifeEvent.gained`:
  let oppTargets := gDc0.battlefield.filter (·.name == toughOppDef.name)
  let divTargets : Array Target := #[.permanent oppTargets[0]!.id, .permanent oppTargets[1]!.id]
  let gDivDone :=
    gDc0.applyTriggeredAbility me
      { word := .when, pattern := .thisEnters, effect := {
          targets := TargetSpec.dividedDamage .creature 7 2
          body := Instruction.dealDamage .allTargets (.const 7) .this { divided := true } } }
      (some llSrc2.id) divTargets #[3, 4]
  let divideLifelinkOk :=
    (gDivDone.player me).life == (gDc0.player me).life + 7 &&
    countLifeGainEvents gDc0 gDivDone == 1 &&
    youGainLifeQueued gDivDone == 1

  mustHold "6a.playersLifelinkOk" playersLifelinkOk &&
  mustHold "6b.creaturesLifelinkOk" creaturesLifelinkOk &&
  mustHold "6c.divideLifelinkOk" divideLifelinkOk &&
  mustHold "6.replay" (replayOk #[gDpSync, gDpPause1, gDpPause2, gDpCompDone, gDcDone, gDivDone])

-- 7. Shared `withBatch` + `EventCause` for `.dealDamageToEachNonSubtypeAndOpponents` & `extortDrain`,
--    and unbatched per-action `BatchId`s with shared `.oneShotEffect` `EventCause` in `drawThenLoseLife`.
#guard
  -- 7a. Saga chapter resolution via `Interpreter` (`.dealDamageToEachNonSubtypeAndOpponents`) shares ONE `BatchId`
  --     and ONE `.oneShotEffect` `EventCause` across creature damage, opponent damage, and lifelink:
  let lifelinkSagaDef : CardDef := {
    name := "P24i3 Lifelink Saga"
    types := #[.enchantment]
    subtypes := #[.saga]
    keywords := #[Keyword.lifelink]
  }
  let toughBearDef : CardDef := { bear with name := "P24i3 Non-Dragon", toughness := some (.fixed 5) }
  let gCh0 := addPermanent (addPermanent miniAfterDraw lifelinkSagaDef me me) toughBearDef opp24i3 opp24i3
  let sagaId := (gCh0.battlefield.filter (·.name == lifelinkSagaDef.name))[0]!.id
  let chEff : Effect := Effect.chapterDealDamageToEachNonSubtypeAndOpponents 2 "Dragon"
  let gCh1 := gCh0.applyAbilityEffect me chEff #[] (some sagaId)
  let chRulesEvts := (gCh1.events.extract gCh0.events.size gCh1.events.size).filter (fun e =>
    match e.change with
    | .rules (.damage (.dealt _)) | .rules (.life (.lost ..)) | .rules (.life (.gained ..)) => true
    | _ => false)
  let chFirstBatch := chRulesEvts[0]!.batch
  let chFirstCause := chRulesEvts[0]!.cause?
  let chapterBatchOk :=
    chRulesEvts.size == 4 && -- creature damage, opp damage, opp life lost, controller lifelink gained
    chFirstBatch.isSome &&
    (match chFirstCause with | some (.oneShotEffect (some _) ..) => true | _ => false) &&
    chRulesEvts.all (fun e => e.batch == chFirstBatch && e.cause? == chFirstCause) &&
    (gCh1.player me).life == (gCh0.player me).life + 4

  -- 7b. Extort (`.bind ⟨0⟩ (.life (.lose .opponents (.const 1))) (.life (.gain .you (.stepMetric .lifeChanged ⟨0⟩)))`)
  --     shares ONE `BatchId` and ONE `.oneShotEffect` `EventCause` across all opponent losses, then gains total life lost:
  let gEx0 := startThreePlayer24i3
  let gEx1 := gEx0.applyEffect me
    { body := .bind ⟨0⟩ (.life (.lose .opponents (.const 1)))
        (.life (.gain .you (.stepMetric .lifeChanged ⟨0⟩))) } #[]
  let exLifeEvts := (gEx1.events.extract gEx0.events.size gEx1.events.size).filter (fun e =>
    match e.change with | .rules (.life _) => true | _ => false)
  let exLossEvts := exLifeEvts.filter (fun e =>
    match e.change with | .rules (.life (.lost ..)) => true | _ => false)
  let exLossCause := exLossEvts[0]!.cause?
  let extortBatchOk :=
    exLifeEvts.size == 3 && -- 2 opponents lose 1 life each + controller gains 2 life
    exLossEvts.size == 2 &&
    (match exLossCause with | some (.oneShotEffect (some _) ..) => true | _ => false) &&
    exLossEvts.all (fun e => e.cause? == exLossCause) &&
    (gEx1.player me).life == (gEx0.player me).life + 2

  -- 7c. Resolving live `nightsWhisper` (CR 121.2) emits 2 individual draw `.moved` events and 1
  --     `LifeEvent.lost` event in 3 DISTINCT `BatchId`s while sharing the SAME `.oneShotEffect` cause:
  let gDlBase :=
    (insertObject miniAfterDraw nightsWhisper me (.hand me)).record
      (GameEvent.manaAdded miniAfterDraw.turnNumber me #[{ mana := .colorless }, { mana := .colored .black }])
  let nwId := (gDlBase.player me).hand.back!
  let gDl0 := mustApply (mustApply gDlBase me (.cast nwId)) me .pay
  let gDl1 := mustApply (mustApply gDl0 me .pass) opp24i3 .pass
  let dlEvts := (gDl1.events.extract gDl0.events.size gDl1.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand _) ..)) | .rules (.life (.lost ..)) => true
    | _ => false)
  let dlCause := dlEvts[0]!.cause?
  let drawLoseUnbatchedOk :=
    dlEvts.size == 3 &&
    dlEvts[0]!.batch.isSome &&
    dlEvts[1]!.batch.isSome &&
    dlEvts[2]!.batch.isSome &&
    dlEvts[0]!.batch != dlEvts[1]!.batch &&
    dlEvts[1]!.batch != dlEvts[2]!.batch &&
    dlEvts[0]!.batch != dlEvts[2]!.batch &&
    (match dlCause with | some (.oneShotEffect (some _) ..) => true | _ => false) &&
    dlEvts.all (fun e => e.cause? == dlCause)

  mustHold "7a.chapterBatchOk" chapterBatchOk &&
  mustHold "7b.extortBatchOk" extortBatchOk &&
  mustHold "7c.drawLoseUnbatchedOk" drawLoseUnbatchedOk &&
  mustHold "7.replay" (replayOk #[gCh1, gEx1, gDl1])

-- 8. Multi-player `count > 1` batched discards (`beginDiscardCards #[me, opp] 2`):
--    preserves `count == 2` for subsequent players, moves each chosen card immediately, and keeps
--    one shared `BatchId` open across all 4 discards so batch triggers fire once per batch/player.
namespace Part4G35

private def playerDiscardWatcherDef : CardDef := {
  bear with
  name := "P24i3 Player Discard Watcher"
  triggeredAbilities := #[
    TriggeredAbility.ofPattern (.discard .any) (Instruction.drawFixed 1)
      (grouping := .perPlayerInBatch)
  ]
}

private def creatureGyWatcherDef : CardDef := {
  bear with
  name := "P24i3 Creature GY Watcher"
  triggeredAbilities := #[
    TriggeredAbility.ofPattern .creatureCardPutIntoYourGy (Instruction.drawFixed 1)
      (grouping := .oncePerBatch)
  ]
}

private def isDiscardPrompt (g : Game) (who : PlayerId) (rest : Array PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain rem _ _ _, .. }) =>
    p == who && rem == rest
  | _ => false

-- 8b. Mid-`beginDiscardCards` departure that pauses on `Pending.chooseReplacement` (CR 610.3
--     `linkedExile` return with `.entersTappedChooseColor`) returns the exiled permanent in its
--     own batch, chains `.restorePausedDiscardBatch`, and restores `dbBid` so remaining discards
--     still share `dbBid` and batch triggers fire once per batch/player:
private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def jailerDef : CardDef := { name := "P24i3 Jailer", types := #[.enchantment] }

private def colorPrisonerDef : CardDef := {
  bear with
  name := "P24i3 Color Prisoner"
  staticAbilities := #[.entersTappedChooseColor]
}

#guard
  let mkDiscardSetup (watcher : CardDef) : Game × ObjectId × ObjectId × ObjectId × ObjectId :=
    let g :=
      insertObject
        (insertObject
          (insertObject
            (insertObject (addPermanent miniAfterDraw watcher me me) bear me (.hand me))
            hero me (.hand me))
          bear opp24i3 (.hand opp24i3))
        hero opp24i3 (.hand opp24i3)
    let m1 := ((g.player me).hand.filter (fun id => (g.object! id).name == bear.name))[0]!
    let m2 := ((g.player me).hand.filter (fun id => (g.object! id).name == hero.name))[0]!
    let o1 := ((g.player opp24i3).hand.filter (fun id => (g.object! id).name == bear.name))[0]!
    let o2 := ((g.player opp24i3).hand.filter (fun id => (g.object! id).name == hero.name))[0]!
    (g, m1, m2, o1, o2)
  let (gDis0, meBear1, meHero2, oppBear1, oppHero2) := mkDiscardSetup playerDiscardWatcherDef
  let gDisStart := gDis0.beginDiscardCards #[me, opp24i3] 2
  let gDis1 := mustApply gDisStart me (.discard meBear1)
  let gDis2 := mustApply gDis1 me (.discard meHero2)
  let gDis3 := mustApply gDis2 opp24i3 (.discard oppBear1)
  let gDis4 := mustApply gDis3 opp24i3 (.discard oppHero2)
  let (gGy0, gyM1, gyM2, gyO1, gyO2) := mkDiscardSetup creatureGyWatcherDef
  let gGyDone :=
    mustApply
      (mustApply
        (mustApply
          (mustApply (gGy0.beginDiscardCards #[me, opp24i3] 2) me (.discard gyM1))
          me (.discard gyM2))
        opp24i3 (.discard gyO1))
      opp24i3 (.discard gyO2)
  let discardMoves := (gDis4.events.extract gDis0.events.size gDis4.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let disBatch := discardMoves[0]!.batch
  let multiDiscardBatchOk :=
    -- `me` gets 2 discards (`2 -> 1`), then `opp` ALSO gets 2 discards (`2 -> 1`), moving each card immediately:
    isDiscardPrompt gDisStart me #[opp24i3] &&
    gDisStart.pendingDiscardsLeft == 2 &&
    isDiscardPrompt gDis1 me #[opp24i3] &&
    gDis1.pendingDiscardsLeft == 1 &&
    ((gDis1.player me).graveyard.any (fun id => (gDis1.object! id).name == bear.name)) &&
    isDiscardPrompt gDis2 opp24i3 #[] &&
    gDis2.pendingDiscardsLeft == 2 &&
    ((gDis2.player me).graveyard.any (fun id => (gDis2.object! id).name == hero.name)) &&
    isDiscardPrompt gDis3 opp24i3 #[] &&
    gDis3.pendingDiscardsLeft == 1 &&
    ((gDis3.player opp24i3).graveyard.any (fun id => (gDis3.object! id).name == bear.name)) &&
    gDis4.pending == .none &&
    ((gDis4.player opp24i3).graveyard.any (fun id => (gDis4.object! id).name == hero.name)) &&
    gDis4.discardBatch.isNone &&
    gDis4.discardCountPerPlayer == 0 &&
    -- All 4 discards share ONE `BatchId`, firing `.playerDiscards` once per player (2) and
    -- `.creatureCardsPutIntoYourGy` once for `me`'s 2 creature cards (1):
    discardMoves.size == 4 &&
    disBatch.isSome &&
    discardMoves.all (fun e => e.batch == disBatch) &&
    (gDis4.waitingTriggers.size + gDis4.stack.size) == 2 &&
    (gGyDone.waitingTriggers.size + gGyDone.stack.size) == 1
  mustHold "8a.multiDiscardBatchOk" multiDiscardBatchOk &&
  mustHold "8.replay" (replayOk #[gDisStart]) &&
  mustHold "8.replay" (replayOk #[gDis1]) &&
  mustHold "8.replay" (replayOk #[gDis2]) &&
  mustHold "8.replay" (replayOk #[gDis3]) &&
  mustHold "8.replay" (replayOk #[gDis4]) &&
  mustHold "8.replay" (replayOk #[gGyDone])

#guard
  let gLvBase :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent startThreePlayer24i3 playerDiscardWatcherDef me me)
          creatureGyWatcherDef me me)
        jailerDef p1 p1)
      colorPrisonerDef p2 .exile
  let lvJailerId := (gLvBase.battlefield.filter (·.name == jailerDef.name))[0]!.id
  let lvPrisonerId := (gLvBase.objects.filter (fun o => o.name == colorPrisonerDef.name && o.zone == .exile))[0]!.id
  let gLv0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject (gLvBase.changeObject lvJailerId (.pushLinkedExile lvPrisonerId)) bear me (.hand me))
          hero me (.hand me))
        bear p2 (.hand p2))
      hero p2 (.hand p2)
  let lvM1 := ((gLv0.player me).hand.filter (fun id => (gLv0.object! id).name == bear.name))[0]!
  let lvM2 := ((gLv0.player me).hand.filter (fun id => (gLv0.object! id).name == hero.name))[0]!
  let lvP2_1 := ((gLv0.player p2).hand.filter (fun id => (gLv0.object! id).name == bear.name))[0]!
  let lvP2_2 := ((gLv0.player p2).hand.filter (fun id => (gLv0.object! id).name == hero.name))[0]!
  let gLvStart := gLv0.beginDiscardCards #[me, p1, p2] 2
  let lvDbBid := gLvStart.discardBatch.map Prod.fst
  let gLv1 := mustApply gLvStart me (.discard lvM1)
  let gLvConceded := mustApply gLv1 p1 .concede
  let lvRepChoices := match gLvConceded.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let gLvResumed := mustApply gLvConceded p2 (.chooseReplacement lvRepChoices[0]!)
  let gLv2 := mustApply gLvResumed me (.discard lvM2)
  let gLv3 := mustApply gLv2 p2 (.discard lvP2_1)
  let gLvDone := mustApply gLv3 p2 (.discard lvP2_2)
  let lvDiscardMoves := (gLvDone.events.extract gLv0.events.size gLvDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let lvReturnMoves := (gLvDone.events.extract gLv0.events.size gLvDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .exile .battlefield ..)) => true
    | _ => false)
  let pausedLeaveKeepsDiscardBatchOk :=
    lvDbBid.isSome &&
    (match gLvConceded.pending with | .chooseReplacement q cs => q == p2 && !cs.isEmpty | _ => false) &&
    (match gLvConceded.currentBatch with | none => false | some (bid, _) => gLvConceded.discardBatch.map Prod.fst != some bid) &&
    isDiscardPrompt gLvResumed me #[p2] &&
    gLvResumed.pendingDiscardsLeft == 1 &&
    gLvResumed.currentBatch.map Prod.fst == lvDbBid &&
    (gLvResumed.permanentsOf p2).any (·.name == colorPrisonerDef.name) &&
    lvReturnMoves.size == 1 &&
    lvReturnMoves[0]!.batch.isSome &&
    lvReturnMoves[0]!.batch != lvDbBid &&
    lvDiscardMoves.size == 4 &&
    lvDiscardMoves.all (fun e => e.batch == lvDbBid) &&
    gLvDone.pending == .chooseTriggerToStack me &&
    gLvDone.discardBatch.isNone &&
    gLvDone.currentBatch.isNone &&
    -- 2 `.playerDiscards` (`me` and `p2`) + 1 `.creatureCardsPutIntoYourGy` (`me`'s 2 creatures) = 3:
    (gLvDone.waitingTriggers.size + gLvDone.stack.size) == 3
  mustHold "8b.pausedLeaveKeepsDiscardBatchOk" pausedLeaveKeepsDiscardBatchOk &&
  mustHold "8.replay" (replayOk #[gLvStart]) &&
  mustHold "8.replay" (replayOk #[gLv1]) &&
  mustHold "8.replay" (replayOk #[gLvConceded]) &&
  mustHold "8.replay" (replayOk #[gLvResumed]) &&
  mustHold "8.replay" (replayOk #[gLv2]) &&
  mustHold "8.replay" (replayOk #[gLv3]) &&
  mustHold "8.replay" (replayOk #[gLvDone])

#guard
  -- 8c. Mid-`beginDiscardCards` departure that ENDS the discard prompt while pausing
  --     on `Pending.chooseReplacement` closes `dbBid` once the replacement finishes and stacks
  --     batch triggers onto `stack`:
  let gEndBase :=
    insertObject
      (addPermanent
        (addPermanent startThreePlayer24i3 playerDiscardWatcherDef me me)
        jailerDef p1 p1)
      colorPrisonerDef p2 .exile
  let endJailerId := (gEndBase.battlefield.filter (·.name == jailerDef.name))[0]!.id
  let endPrisonerId := (gEndBase.objects.filter (fun o => o.name == colorPrisonerDef.name && o.zone == .exile))[0]!.id
  let gEnd0 := gEndBase.changeObject endJailerId (.pushLinkedExile endPrisonerId)
  let meEndCard := (gEnd0.player me).hand[0]!
  let gEndStart := gEnd0.beginDiscardCards #[me, p1] 1
  let gEnd1 := mustApply gEndStart me (.discard meEndCard)
  let gEndConceded := mustApply gEnd1 p1 .concede
  let endRepChoices := match gEndConceded.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let gEndDone := mustApply gEndConceded p2 (.chooseReplacement endRepChoices[0]!)
  let pausedLeaveEndsDiscardBatchOk :=
    isDiscardPrompt gEnd1 p1 #[] &&
    (match gEndConceded.pending with | .chooseReplacement q cs => q == p2 && !cs.isEmpty | _ => false) &&
    gEndConceded.discardBatch.isNone &&
    gEndDone.pending == .none &&
    gEndDone.discardBatch.isNone &&
    gEndDone.currentBatch.isNone &&
    gEndDone.continuations.isEmpty &&
    (gEndDone.permanentsOf p2).any (·.name == colorPrisonerDef.name) &&
    gEndDone.stack.size == 1
  mustHold "8c.pausedLeaveEndsDiscardBatchOk" pausedLeaveEndsDiscardBatchOk &&
  mustHold "8.replay" (replayOk #[gEndStart]) &&
  mustHold "8.replay" (replayOk #[gEnd1]) &&
  mustHold "8.replay" (replayOk #[gEndConceded]) &&
  mustHold "8.replay" (replayOk #[gEndDone])

end Part4G35

end Phase24Item3EventAlignment

end Mtg.Engine.EventTests
