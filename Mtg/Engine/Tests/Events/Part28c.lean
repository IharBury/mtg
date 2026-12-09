import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-!
## Phase 16 — Live-Catalog Library-Exile, Hand-Put, Stack/Cast, Delayed-Trigger & Pause-Safety Regressions

Verifies Defect #19 (live *The Borg Queen* + multi-player APNAP `exileWhileRevealing`,
paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*,
*Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, *Chief Montgomery Scott*,
*Infinite Diversity*, *Q, Stacking the Deck*, *Mosswort Bridge* exiled land/nonland +
general `permSpec.condition?` + resolution-cast payment modifiers, and *Captain Benjamin Sisko*)
and Defect #20 (*The Wrath of Khan* Ch. I, *Dr. Leonard "Bones" McCoy* Mode 2,
*U.S.S. Farragut, Bold Explorer*, paused-exile `linkToSource`/`grantPlayPerm?`,
multi-object `execMoveLoopStep` non-SBA `ownerChoosesTopBottom`, `mayTransformOnEnter` parity,
and pause-safe `execAssimilateObjects` with ETB triggers), plus `replayOk` determinism.
-/
section Phase16Regressions

-- Block 1: Defect #19 — library-exile, paused-ETB bind outcomes, hand-put, stack/cast & payment modifiers.
namespace Part28cG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2

private def landA : CardDef := { name := "P16 Land A", types := #[.land], subtypes := #[.forest] }

private def landB : CardDef := { name := "P16 Land B", types := #[.land], subtypes := #[.island] }

private def landC : CardDef := { name := "P16 Land C", types := #[.land], subtypes := #[.mountain] }

private def shockLand : CardDef := {
  name := "P16 Shock Land", types := #[.land], subtypes := #[.plains]
  staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
}

private def shockRelic3 : CardDef := {
  name := "P16 Shock Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact]
  staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
}

private def crBear : CardDef := creature "P16 Green Bear" (ManaCost.ofColor .green) #[.bear] 2 2

private def crElf : CardDef := creature "P16 Elf" (ManaCost.ofColor .green) #[.elf] 2 2

private def crBorg : CardDef := {
  creature "P16 Borg Drone" (ManaCost.ofGeneric 2) #[.borg] 2 2 with
  types := #[.artifact, .creature]
}

private def crBig10 : CardDef := creature "P16 Titan" (ManaCost.ofGeneric 6) #[.giant] 10 10

private def crOgre : CardDef := creature "P16 Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3

private def instMv1 : CardDef := {
  name := "P16 Gain One", manaCost := ManaCost.ofColor .white, types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def sorcMv2 : CardDef := {
  name := "P16 Gain Two", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def sorcMv4 : CardDef := {
  name := "P16 Gain Four", manaCost := ManaCost.ofGeneric 4, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 4 }
}

private def greenSorc1 : CardDef := {
  name := "P16 Green Boon", manaCost := ManaCost.ofColor .green, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

-- 1. Live *The Borg Queen* (`exileWhileRevealing` + assimilate + missed cards on bottom random)
--    plus general multi-player APNAP `exileWhileRevealing`.
private def gBq0 :=
  insertObject (insertObject (insertObject
    (addPermanent g0 theBorgQueen p0 p0)
    crOgre p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)

private def bqId := (gBq0.permanentsOf p0).find? (·.name == theBorgQueen.name) |>.get!.id

private def gBqMid := gBq0.applyTriggeredAbility p0 theBorgQueen.triggeredAbilities[0]! (some bqId) #[.player p1]

private def gBqDone := (gBqMid.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

private def mpExileEff : Effect := {
  body := .player (.inspectLibrary {
    source := .revealUntil (.matching .opponent .any) (.hasType .creature) (.const 1) true
    action := .moveAll (.battlefield .controller) {} (.all #[])
    rest := .bottomRandom
    chooser := .you
  })
}

private def gMpEx0 :=
  insertObject (insertObject (insertObject (insertObject g3
    crBear p1 (.library p1)) instMv1 p1 (.library p1))
    crOgre p2 (.library p2)) sorcMv2 p2 (.library p2)

private def gMpExDone := gMpEx0.applyEffect p0 mpExileEff #[]

-- 2. Paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*:
--    CR 616.1 ETB replacement pause must preserve bound `StepOutcome` for `.bindClose`.
private def gJhPause0 :=
  insertObject (insertObject (insertObject
    (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
    shockRelic3 p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)

private def jhPId := (gJhPause0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id

private def gJhPaused := gJhPause0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhPId) #[.player p1]

private def gJhAfterRepl := mustApply gJhPaused p0 .decline -- enter tapped

private def gJhResumed := (gJhAfterRepl.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

-- *Will Riker* paused on `shockLand` (plus second land `landB`): both lands enter,
-- `.bindClose` captures both, and the `.stepBegins .end (.player .you)` delayed trigger
-- ignores opponent's end step and sacrifices both at `p0`'s next end step!
private def gWrOppTurn0 :=
  insertObject (insertObject (insertObject (insertObject
    (addPermanent g0.startNextTurnAndBegin willRikerFirstInTheField p0 p0)
    landB p0 (.library p0)) instMv1 p0 (.library p0))
    shockLand p0 (.library p0)) sorcMv2 p0 (.library p0)

private def wrId := (gWrOppTurn0.permanentsOf p0).find? (·.name == willRikerFirstInTheField.name) |>.get!.id

private def gWrPaused := gWrOppTurn0.applyTriggeredAbility p0 willRikerFirstInTheField.triggeredAbilities[0]! (some wrId)

private def gWrAfterRepl := mustApply gWrPaused p0 .decline

private def gWrDone := (gWrAfterRepl.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

private def gWrOppEnd := gWrDone.beginStep .end

private def gWrMyTurn := gWrOppEnd.startNextTurnAndBegin

private def gWrMyEnd := gWrMyTurn.beginStep .end

private def gWrSacDone := gWrMyEnd.resolveTop

-- 3. Optional hand-put multi-count & enter modifiers:
--    *Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, and *Chief Montgomery Scott*.
private def gArex0 :=
  insertObject (insertObject (insertObject (insertObject
    (addPermanent g0 ltArexEverAdapting p0 p0)
    landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)) crBear p0 (.hand p0)

private def arexId := (gArex0.permanentsOf p0).find? (·.name == ltArexEverAdapting.name) |>.get!.id

private def arexHandLands := ((gArex0.player p0).hand).filter fun id => (gArex0.object! id).name.startsWith "P16 Land"

private def gArexP := gArex0.applyTriggeredAbility p0 ltArexEverAdapting.triggeredAbilities[0]! (some arexId)

private def gArexPut2 := mustApply gArexP p0 (.choosePermanents #[arexHandLands[0]!, arexHandLands[1]!])

private def gArexDecl := mustApply gArexP p0 .decline

-- *Starfleet Communicator*: 3 creatures equipped with Communicators → 2 OTHER equipped creatures →
-- draws 2, prompts `up to 2` lands from hand tapped!
private def gComm0 :=
  insertObject (insertObject (insertObject
    (addPermanent (addPermanent (addPermanent
      (addPermanent (addPermanent (addPermanent g0
        crBear p0 p0) crElf p0 p0) crOgre p0 p0)
        starfleetCommunicator p0 p0) starfleetCommunicator p0 p0) starfleetCommunicator p0 p0)
    landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)

private def commHosts := #[
  (gComm0.permanentsOf p0).find? (·.name == crBear.name) |>.get!,
  (gComm0.permanentsOf p0).find? (·.name == crElf.name) |>.get!,
  (gComm0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!
]

private def commEquips := (gComm0.permanentsOf p0).filter (·.name == starfleetCommunicator.name)

private def gCommEq :=
  ((gComm0.attachSourceTo commEquips[0]! commHosts[0]! (cause := some testCause)).attachSourceTo
    commEquips[1]! commHosts[1]! (cause := some testCause)).attachSourceTo
    commEquips[2]! commHosts[2]! (cause := some testCause)

private def commTrig := (gCommEq.triggeredAbilities (gCommEq.object! commHosts[0]!.id))[0]!

private def commLandIds := ((gCommEq.player p0).hand).filter fun id => (gCommEq.object! id).name.startsWith "P16 Land"

private def gCommP := gCommEq.applyTriggeredAbility p0 commTrig (some commHosts[0]!.id)

private def gCommDone := mustApply gCommP p0 (.choosePermanents #[commLandIds[0]!, commLandIds[1]!])

-- *Chief Montgomery Scott*: 2 `landA` + 1 `landB` + 1 `landC` = 3 differently named lands.
-- Creature gets 3 +1/+1 counters (0 charge); Spacecraft gets 3 charge counters (0 +1/+1).
private def gScottBase :=
  insertObject (insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent
      (addPermanent g0 chiefMontgomeryScott p0 p0)
      landA p0 p0) landA p0 p0) landB p0 p0) landC p0 p0)
    crBear p0 (.hand p0)) uSSFarragutBoldExplorer p0 (.hand p0)

private def scottId := (gScottBase.permanentsOf p0).find? (·.name == chiefMontgomeryScott.name) |>.get!.id

private def scottBearHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == crBear.name) |>.get!

private def scottShipHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == uSSFarragutBoldExplorer.name) |>.get!

private def gScottP := gScottBase.applyUnifiedAbility p0 chiefMontgomeryScott.activatedAbilities[0]!.effect #[] (some scottId)

private def gScottCr := mustApply gScottP p0 (.choosePermanents #[scottBearHandId])

private def gScottShip := mustApply gScottP p0 (.choosePermanents #[scottShipHandId])

-- 4. Live *Infinite Diversity* (CR 707.12 exiled copies + multi-cast + cease on finish)
--    and *Q, Stacking the Deck* (CR 707.12 paid exiled copy + cease on decline).
private def gId0 :=
  insertObject (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crBorg p0 p0)
    instMv1 p0 (.graveyard p0)

private def idGyCard := (gId0.player p0).graveyard.back!

private def gIdP1 := gId0.applyEffect p0 infiniteDiversity.spellEffect.get! #[.card idGyCard]

private def idCopies :=
  match gIdP1.pending with
  | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
  | _ => #[]

private def gIdCast1 := mustApply gIdP1 p0 (.cast idCopies[0]!)

private def gIdCast2 := mustApply gIdCast1 p0 (.cast idCopies[1]!)

private def gIdDecl2 := mustApply gIdCast1 p0 .decline

-- *Q, Stacking the Deck*: copy exiled nonland card, cast for mana or decline to cease copy.
private def qGrantedEff : Effect := {
  body := .bind ⟨0⟩
    (.stack (.copyStackObject .this (.const 1) false))
    (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩)
      { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := true }))
}

private def gQ0 :=
  (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .green) 1 (cause := some testCause)

private def qExId := (gQ0.objects.filter (·.zone == .exile)).back!.id

private def gQP := gQ0.applyUnifiedAbility p0 qGrantedEff #[] (some qExId)

private def qCopyId :=
  match gQP.pending with
  | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
  | _ => ⟨0⟩

private def gQDecl := mustApply gQP p0 .decline

private def gQCast0 := mustApply gQP p0 (.cast qCopyId)

private def gQCast := mustApply gQCast0 p0 .pay

-- 5. Live *Mosswort Bridge* (face-down exiled land + nonland at power ≥ 10, land-play limits),
--    general `permSpec.condition?` (`castNow` + non-`castNow`), and resolution-cast payment modifiers.
private def gMbLandLow0 := insertObject (addPermanent g0 mosswortBridge p0 p0) landA p0 .exile none { faceDown := true }

private def mbId := (gMbLandLow0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id

private def mbExLandId := (gMbLandLow0.objects.filter (·.zone == .exile)).back!.id

private def gMbLandLow := gMbLandLow0.changeObject mbId (.pushLinkedExile mbExLandId)

private def gMbLowAct := gMbLandLow.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)

private def gMbLandHigh := addPermanent gMbLandLow crBig10 p0 p0

private def gMbLandP := gMbLandHigh.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)

private def gMbLandPlay := mustApply gMbLandP p0 (.playLand mbExLandId)

private def gMbLandChoose := mustApply gMbLandP p0 (.choosePermanents #[mbExLandId])

private def gMbSpell0 :=
  insertObject (addPermanent (addPermanent g0 mosswortBridge p0 p0) crBig10 p0 p0)
    sorcMv4 p0 .exile none { faceDown := true }

private def mbSpellBridgeId := (gMbSpell0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id

private def mbExSpellId := (gMbSpell0.objects.filter (·.zone == .exile)).back!.id

private def gMbSpellP :=
  (gMbSpell0.changeObject mbSpellBridgeId (.pushLinkedExile mbExSpellId)).applyUnifiedAbility p0
    mosswortBridge.activatedAbilities[1]!.effect #[] (some mbSpellBridgeId)

private def gMbSpellCast := mustApply gMbSpellP p0 (.cast mbExSpellId)

-- General `permSpec.condition?` (artifact controlled) for both `castNow = true` and `castNow = false`:
private def artCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))

private def artDef : CardDef := { name := "P16 Key Artifact", types := #[.artifact] }

private def condCastNowEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := true, castNow := true, condition? := some artCond })
}

private def gCondNowNoArt := (insertObject g0 instMv1 p0 .exile).applyEffect p0 condCastNowEff #[]

private def gCondNowWithArt := (addPermanent (insertObject g0 instMv1 p0 .exile) artDef p0 p0).applyEffect p0 condCastNowEff #[]

private def condPermEff : Effect := {
  body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
    { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, condition? := some artCond } }
}

private def gCondPermNoArt := (insertObject g0 instMv1 p0 (.hand p0)).applyEffect p0 condPermEff #[]

private def gCondPermWithArt := addPermanent gCondPermNoArt artDef p0 p0

-- Resolution-cast payment modifiers: `payLifeInsteadOfMana` (pays 2 life; rejected at 1 life)
-- and `anyManaColor := true, extraGenericCost := 1` (pays `{1}{G}` with `{R}{R}`).
private def payLifeCastEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := false, payLifeInsteadOfMana := true, castNow := true })
}

private def gPlCast0 := insertObject g0 sorcMv2 p0 .exile

private def plExId := (gPlCast0.objects.filter (·.zone == .exile)).back!.id

private def gPlCastP := gPlCast0.applyEffect p0 payLifeCastEff #[]

private def gPlCastProp := mustApply gPlCastP p0 (.cast plExId)

private def gPlCastDone := mustApply gPlCastProp p0 .pay

private def anyTaxCastEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := false, anyManaColor := true, extraGenericCost := 1, castNow := true })
}

private def gAtCast0 :=
  (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .red) 2 (cause := some testCause)

private def atExId := (gAtCast0.objects.filter (·.zone == .exile)).back!.id

private def gAtCastP := gAtCast0.applyEffect p0 anyTaxCastEff #[]

private def gAtCastProp := mustApply gAtCastP p0 (.cast atExId)

private def gAtCastPaid := mustApply gAtCastProp p0 .pay

#guard
  let bqLib := (gBq0.player p1).library
  let bqOgreId := bqLib[bqLib.size - 3]!
  let bqLib0 := bqLib.size
  let bqAssimilated? := (gBqDone.permanentsOf p0).find? (·.name == crOgre.name)
  let bqExileEmpty := !(gBqDone.objects.any (·.zone == .exile))
  let borgQueenOk :=
    (match gBqMid.pending with
     | .resolveRandom (.orderInto ids (.library q) _) => q == p1 && ids.size == 2
     | _ => false) &&
    gBqDone.pending == .none &&
    bqAssimilated?.any (fun o =>
      o.id != bqOgreId &&
      gBqDone.controlledBy o p0 &&
      o.status.plusOnePlusOne == 1 &&
      gBqDone.isArtifact o && gBqDone.isCreature o &&
      gBqDone.hasSubtype o .borg && !gBqDone.hasSubtype o .ogre) &&
    bqExileEmpty &&
    (gBqDone.player p1).library.size == bqLib0 - 1
  let mpP1Lib0 := (gMpEx0.player p1).library.size
  let mpP2Lib0 := (gMpEx0.player p2).library.size
  let mpExileOk :=
    gMpExDone.pending == .none &&
    (gMpExDone.permanentsOf p0).any (·.name == crBear.name) &&
    (gMpExDone.permanentsOf p0).any (·.name == crOgre.name) &&
    !(gMpExDone.objects.any (·.zone == .exile)) &&
    (gMpExDone.player p1).library.size == mpP1Lib0 - 1 &&
    (gMpExDone.player p2).library.size == mpP2Lib0 - 1
  mustHold "p16_borgQueen" borgQueenOk &&
  mustHold "p16_mpExile" mpExileOk

#guard
  let jhoiraPausedOk :=
    (match gJhPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gJhResumed.pending == .none &&
    (gJhResumed.permanentsOf p0).any (fun o => o.name == shockRelic3.name && o.status.tapped) &&
    (gJhResumed.player p0).life == (gJhPause0.player p0).life - 3
  let willRikerPausedOk :=
    (match gWrPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gWrDone.pending == .none &&
    (gWrDone.permanentsOf p0).any (fun o => o.name == shockLand.name && o.status.tapped) &&
    (gWrDone.permanentsOf p0).any (·.name == landB.name) &&
    gWrOppEnd.stack.isEmpty && -- opponent's end step does NOT trigger "your next end step"
    (gWrOppEnd.permanentsOf p0).any (·.name == shockLand.name) &&
    gWrMyEnd.stack.size == 1 &&
    !(gWrSacDone.permanentsOf p0).any (·.name == shockLand.name) &&
    !(gWrSacDone.permanentsOf p0).any (·.name == landB.name)
  mustHold "p16_jhoiraPaused" jhoiraPausedOk &&
  mustHold "p16_willRikerPaused" willRikerPausedOk

#guard
  let ltArexOk :=
    (match gArexP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 3 true && spec.candidates.size ≥ 3
     | _ => false) &&
    gArexPut2.pending == .none &&
    (gArexPut2.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gArexPut2.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped) &&
    gArexDecl.pending == .none &&
    !(gArexDecl.permanentsOf p0).any (·.name == landA.name)
  let commHandBefore := (gCommEq.player p0).hand.size
  let starfleetCommOk :=
    (gCommP.player p0).hand.size == commHandBefore + 2 &&
    (match gCommP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gCommDone.pending == .none &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped)
  mustHold "p16_ltArex" ltArexOk &&
  mustHold "p16_starfleetComm" starfleetCommOk

#guard
  let scottCrObj? := (gScottCr.permanentsOf p0).find? (·.name == crBear.name)
  let scottShipObj? := (gScottShip.permanentsOf p0).find? (·.name == uSSFarragutBoldExplorer.name)
  let montgomeryScottOk :=
    (match gScottP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 1 true && spec.candidates.size == 2
     | _ => false) &&
    gScottCr.pending == .none &&
    scottCrObj?.any (fun o => o.status.plusOnePlusOne == 3 && o.status.counterCount .charge == 0) &&
    gScottShip.pending == .none &&
    scottShipObj?.any (fun o => o.status.counterCount .charge == 3 && o.status.plusOnePlusOne == 0)
  mustHold "p16_montgomeryScott" montgomeryScottOk

#guard
  let infiniteDiversityOk :=
    (match gIdP1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 2 && spec.withoutPaying &&
         spec.cleanup == .multiExile 2 && spec.ceaseCopiesOnFinish
     | _ => false) &&
    (match gIdCast1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible == #[idCopies[1]!] && spec.cleanup == .multiExile 1 &&
         spec.ceaseCopiesOnFinish
     | _ => false) &&
    gIdCast2.pending == .none &&
    gIdCast2.stack.size == 2 &&
    !(gIdCast2.objects.any fun o => o.zone == .exile && o.isCopy) &&
    gIdDecl2.pending == .none &&
    gIdDecl2.stack.size == 1 &&
    !(gIdDecl2.objects.any fun o => o.zone == .exile && o.isCopy)
  mustHold "p16_infiniteDiversity" infiniteDiversityOk

#guard
  let qCopyOk :=
    (match gQP.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 1 && !spec.withoutPaying && spec.cleanup == .ceaseCopy
     | _ => false) &&
    gQDecl.pending == .none &&
    (gQDecl.findObject? qCopyId).isNone &&
    gQCast.pending == .none &&
    gQCast.stack.size == 1 &&
    (gQCast.findObject? qCopyId).isNone
  mustHold "p16_qCopy" qCopyOk

#guard
  let gMbLandOppP :=
    (addPermanent (gMbLandLow.startNextTurnAndBegin) crBig10 p0 p0).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let mbOppTurnLandErr := !(gMbLandOppP.apply p0 (.playLand mbExLandId)).isOk
  let mosswortBridgeOk :=
    gMbLowAct.pending == .none &&
    (match gMbLandP.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.landsAllowed && spec.withoutPaying && spec.eligible == #[mbExLandId]
     | _ => false) &&
    gMbLandPlay.pending == .none &&
    (gMbLandPlay.permanentsOf p0).any (fun o => o.name == landA.name && !o.status.faceDown) &&
    gMbLandPlay.loggedLandsPlayed p0 == 1 &&
    gMbLandChoose.pending == .none &&
    (gMbLandChoose.permanentsOf p0).any (fun o => o.name == landA.name && !o.status.faceDown) &&
    mbOppTurnLandErr &&
    gMbSpellCast.pending == .none &&
    gMbSpellCast.stack.size == 1
  mustHold "p16_mosswortBridge" mosswortBridgeOk

#guard
  let condPermExObj := (gCondPermNoArt.objects.filter (·.zone == .exile)).back!
  let gPlCastLowP := (gPlCast0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeCastEff #[]
  let plCastLowErr := !(gPlCastLowP.apply p0 (.cast plExId)).isOk
  let condAndPayModsOk :=
    gCondNowNoArt.pending == .none &&
    (match gCondNowWithArt.pending with | .resolutionChoice _ (.castDuringResolution _) => true | _ => false) &&
    !gCondPermNoArt.mayPlayFromExile p0 condPermExObj &&
    gCondPermWithArt.mayPlayFromExile p0 (gCondPermWithArt.object! condPermExObj.id) &&
    gPlCastProp.proposedSpell.any (fun pr => pr.payLife == 2 && !pr.cost.includesManaPayment) &&
    gPlCastDone.pending == .none &&
    gPlCastDone.stack.size == 1 &&
    (gPlCastDone.player p0).life == (gPlCast0.player p0).life - 2 &&
    plCastLowErr &&
    gAtCastProp.proposedSpell.any (fun pr =>
      pr.cost.manaValue == 2 && pr.origPerm.any (fun pm => pm.anyMana && pm.extraGenericCost == 1)) &&
    gAtCastPaid.pending == .none && gAtCastPaid.stack.size == 1
  mustHold "p16_condAndPayMods" condAndPayModsOk

#guard
  let crOfficer : CardDef := creature "P16 Officer" (ManaCost.ofGeneric 1) #[.human, .officer] 2 2
  let sorcMv3 : CardDef := {
    name := "P16 Gain Three", manaCost := ManaCost.ofGeneric 3, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  -- 6. Live *Captain Benjamin Sisko*: exiles top 5, evaluates `.isKind .spell` on exiled cards
  --    against Officer count (2), offers only MV ≤ 2 nonlands, loops interactively for multiple casts,
  --    and leaves uncast cards in exile without lingering `playFromExile` permissions.
  let gSisko0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject
      (addPermanent (addPermanent g0 captainBenjaminSisko p0 p0) crOfficer p0 p0)
      landA p0 (.library p0)) sorcMv4 p0 (.library p0))
      sorcMv2 p0 (.library p0)) instMv1 p0 (.library p0)) sorcMv3 p0 (.library p0)
  let siskoId := (gSisko0.permanentsOf p0).find? (·.name == captainBenjaminSisko.name) |>.get!.id
  let gSiskoP1 := gSisko0.applyUnifiedAbility p0 captainBenjaminSisko.activatedAbilities[0]!.effect #[] (some siskoId)
  let siskoElig :=
    match gSiskoP1.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
    | _ => #[]
  let gSiskoCast1 := mustApply gSiskoP1 p0 (.cast siskoElig[0]!)
  let gSiskoCast2 := mustApply gSiskoCast1 p0 (.cast siskoElig[1]!)
  let gSiskoDecl2 := mustApply gSiskoCast1 p0 .decline
  let siskoNoLingeringPerm :=
    !(gSiskoDecl2.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile ..) _ => true | _ => false)
  let siskoOk :=
    (match gSiskoP1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 2 && spec.withoutPaying && spec.cleanup == .multiExile 2
     | _ => false) &&
    siskoElig.all (fun id =>
      (gSiskoP1.findObject? id).any fun o => o.name == instMv1.name || o.name == sorcMv2.name) &&
    (match gSiskoCast1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible == #[siskoElig[1]!] && spec.cleanup == .multiExile 1
     | _ => false) &&
    gSiskoCast2.pending == .none && gSiskoCast2.stack.size == 2 &&
    gSiskoDecl2.pending == .none && gSiskoDecl2.stack.size == 1 &&
    siskoNoLingeringPerm
  mustHold "p16_sisko" siskoOk &&
  mustHold "p16.block1.replay" (replayOk #[
    gBqMid, gBqDone, gMpExDone,
    gJhPaused, gJhResumed, gWrPaused, gWrDone, gWrSacDone,
    gArexPut2, gArexDecl, gCommDone, gScottCr, gScottShip,
    gIdCast2, gIdDecl2, gQDecl, gQCast,
    gMbLowAct, gMbLandPlay, gMbLandChoose, gMbSpellCast,
    gCondNowNoArt, gCondNowWithArt, gCondPermWithArt, gPlCastDone, gAtCastPaid,
    gSiskoCast2, gSiskoDecl2
  ])

-- Block 2: Defect #20 — generic delayed triggers & multi-object pause-safety regressions.

end Part28cG1

namespace Part28cG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def crBear : CardDef := creature "P16B Bear" (ManaCost.ofColor .green) #[.bear] 2 2

private def crOgre : CardDef := creature "P16B Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3

private def leyADef : CardDef := { name := "P16B LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P16B LeyB", types := #[.enchantment] }

private def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

-- 10. Pause-safety regressions:
-- (a) Paused-exile `linkToSource` & `grantPlayPerm?` (`afterExileMove`):
private def gExPauseBase :=
  insertObject (addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0)
    crOgre p0 (.hand p0)

private def pLeyA := (gExPauseBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def pLeyB := (gExPauseBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def exRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }

private def exRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }

private def gExPauseSetup :=
  (gExPauseBase.createEffect
    (.replacement {
      id := exRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := exRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

#guard
  let crBig5 : CardDef := creature "P16B Giant" (ManaCost.ofGeneric 4) #[.giant] 5 5
  -- 7. Live *The Wrath of Khan* Ch. I: deals 4 damage, fires once at beginning of combat this turn
  --    to gain control + untap + haste `.target 0`, and expires at cleanup if combat never occurs.
  let gWok0 :=
    insertObject (addPermanent g0 theWrathOfKhan p0 p0) crBig5 p1 .battlefield (some p1) { tapped := true }
  let wokId := (gWok0.permanentsOf p0).find? (·.name == theWrathOfKhan.name) |>.get!.id
  let wokTgtId := (gWok0.permanentsOf p1).find? (·.name == crBig5.name) |>.get!.id
  let gWokCh1 := gWok0.applyTriggeredAbility p0 theWrathOfKhan.triggeredAbilities[0]! (some wokId) #[.permanent wokTgtId]
  let gWokBoc := gWokCh1.beginStep .beginningOfCombat
  let gWokRes := gWokBoc.resolveTop
  let gWokBoc2 := gWokRes.beginStep .beginningOfCombat
  let gWokNextTurnBoc := (gWokCh1.startNextTurnAndBegin).beginStep .beginningOfCombat
  let wokObj := gWokRes.object! wokTgtId
  let wrathOfKhanOk :=
    (gWokCh1.object! wokTgtId).status.damage == 4 &&
    gWokBoc.stack.size == 1 &&
    gWokRes.controlledBy wokObj p0 &&
    !wokObj.status.tapped &&
    gWokRes.hasKeyword wokObj (· == Keyword.haste) &&
    gWokBoc2.stack.isEmpty && -- one-shot: second combat does not re-trigger
    gWokNextTurnBoc.stack.isEmpty -- expired at cleanup
  mustHold "p16_wrathOfKhan" wrathOfKhanOk &&
  mustHold "p16.block2.replay" (replayOk #[gWokRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gWokBoc2]) &&
  mustHold "p16.block2.replay" (replayOk #[gWokNextTurnBoc])

#guard
  -- 8. Live *Dr. Leonard "Bones" McCoy* Mode 2:
  --    (a) target creature dies → returns at next end step under owner's control with +1/+1 counter
  --        (no Synthetic Destiny log);
  --    (b) exiled from graveyard before end step → inner trigger does nothing (CR 400.7);
  --    (c) never dies this turn → outer expires at cleanup and dying next turn does not trigger.
  let gMc0 := addPermanent (addPermanent g0 drLeonardBonesMcCoy p0 p0) crOgre p1 p1
  let mcObj := (gMc0.permanentsOf p0).find? (·.name == drLeonardBonesMcCoy.name) |>.get!
  let mcTgtId := (gMc0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let gMcTrigP := gMc0.putTriggeredAbilityOnStack p0 mcObj drLeonardBonesMcCoy.triggeredAbilities[0]! "enters"
  let gMcMode1 := mustApply gMcTrigP p0 (.chooseMode 1)
  let gMcTgted := mustApply gMcMode1 p0 (.target (.permanent mcTgtId))
  let gMcMode2 := gMcTgted.resolveTop
  let gMcDied := (gMcMode2.destroyPermanent (gMcMode2.object! mcTgtId) (cause := some testCause)).receivePriority p0
  let gMcOuterRes := gMcDied.resolveTop
  let gMcEnd := gMcOuterRes.beginStep .end
  let gMcRet := gMcEnd.resolveTop
  let mcRetObj? := (gMcRet.permanentsOf p1).find? (·.name == crOgre.name)
  -- (b) Exiled from graveyard before end step:
  let mcGyId := (gMcOuterRes.player p1).graveyard.back!
  let (gMcExiled, _) := gMcOuterRes.move mcGyId .exile none (cause := some testCause)
  let gMcExEnd := (gMcExiled.beginStep .end).resolveTop
  -- (c) Expires at cleanup if it never dies this turn:
  let gMcNextTurn := gMcMode2.startNextTurnAndBegin
  let gMcNextDied := (gMcNextTurn.destroyPermanent (gMcNextTurn.object! mcTgtId) (cause := some testCause)).receivePriority p0
  let mcCoyOk :=
    gMcDied.stack.size == 1 &&
    !gMcOuterRes.log.any (fun s => mentions s "Those creatures return as revealed cards") &&
    gMcEnd.stack.size == 1 &&
    mcRetObj?.any (fun o => gMcRet.controlledBy o p1 && o.status.plusOnePlusOne == 1) &&
    !(gMcExEnd.permanentsOf p1).any (·.name == crOgre.name) &&
    gMcNextDied.stack.isEmpty
  mustHold "p16_mcCoy" mcCoyOk &&
  mustHold "p16.block2.replay" (replayOk #[gMcRet]) &&
  mustHold "p16.block2.replay" (replayOk #[gMcExEnd]) &&
  mustHold "p16.block2.replay" (replayOk #[gMcNextDied])

#guard
  -- 9. Live *U.S.S. Farragut, Bold Explorer*: landfall puts creature from hand with haste,
  --    no Synthetic Destiny log, at next end step puts it on bottom of library and queues
  --    reflexive draw-1 trigger.
  let gFar0 := insertObject (addPermanent g0 uSSFarragutBoldExplorer p0 p0) crBear p0 (.hand p0)
  let farId := (gFar0.permanentsOf p0).find? (·.name == uSSFarragutBoldExplorer.name) |>.get!.id
  let farBearHandId := (gFar0.player p0).hand.back!
  let gFarP := gFar0.applyTriggeredAbility p0 uSSFarragutBoldExplorer.triggeredAbilities[0]! (some farId)
  let gFarPut := mustApply gFarP p0 (.choosePermanents #[farBearHandId])
  let farBfBear? := (gFarPut.permanentsOf p0).find? (·.name == crBear.name)
  let gFarEnd := gFarPut.beginStep .end
  let gFarEndRes := gFarEnd.resolveTop.receivePriority p0 -- puts creature on bottom & stacks reflexive draw trigger
  let gFarDrawRes := gFarEndRes.resolveTop
  let farragutOk :=
    farBfBear?.any (fun o => gFarPut.hasKeyword o (· == Keyword.haste)) &&
    !gFarPut.log.any (fun s => mentions s "Those creatures return as revealed cards") &&
    gFarEnd.stack.size == 1 &&
    !(gFarEndRes.permanentsOf p0).any (·.name == crBear.name) &&
    (gFarEndRes.player p0).library[0]?.any (fun id => (gFarEndRes.object! id).name == crBear.name) &&
    gFarEndRes.stack.size == 1 &&
    (gFarDrawRes.player p0).hand.size == (gFarPut.player p0).hand.size + 1
  let exSrcId := (gExPauseBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let exileMetaEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
      { linkToSource := true
        grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } }
  }
  let gExPaused :=
    (gExPauseSetup.change (.pending (.chooseReplacement p0 #[exRidA, exRidB]))).applyUnifiedAbility p0
      exileMetaEff #[] (some exSrcId)
  let gExResumed := mustApply gExPaused p0 (.chooseReplacement exRidA)
  let exMovedObj? := gExResumed.objects.find? (fun o => o.zone == .exile && o.name == crOgre.name)
  let pausedExileMetaOk :=
    gExPaused.pending == .chooseReplacement p0 #[exRidA, exRidB] &&
    gExResumed.pending == .none &&
    exMovedObj?.any (fun o =>
      (gExResumed.object! exSrcId).leaveTriggerExile.contains o.id &&
      gExResumed.mayPlayFromExile p0 o)
  mustHold "p16_farragut" farragutOk &&
  mustHold "p16.block2.replay" (replayOk #[gFarPut]) &&
  mustHold "p16.block2.replay" (replayOk #[gFarEndRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gFarDrawRes]) &&
  mustHold "p16_pausedExileMeta" pausedExileMetaOk &&
  mustHold "p16.block2.replay" (replayOk #[gExResumed])

#guard
  -- (b) Multi-object `execMoveLoopStep` non-SBA prompt preservation & `ownerChoosesTopBottom`
  --     on non-`.target 0` objects (`ctx.targets == #[]`):
  let gTb0 := addPermanent (addPermanent g0 crBear p1 p1) crOgre p1 p1
  let topBotMultiEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))
      (.library .owner .top true) .put {}
  }
  let gTbP1 := gTb0.applyEffect p0 topBotMultiEff #[]
  let gTbP2 := mustApply gTbP1 p1 (.chooseMode 0) -- first creature (`crBear`) on top
  let gTbDone := mustApply gTbP2 p1 (.chooseMode 1) -- second creature (`crOgre`) on bottom
  let multiTopBotOk :=
    (match gTbP1.pending with | .resolutionChoice who (.chooseOption (.mode ..)) => who == p1 | _ => false) &&
    (match gTbP2.pending with | .resolutionChoice who (.chooseOption (.mode ..)) => who == p1 | _ => false) &&
    gTbDone.pending == .none &&
    (gTbDone.permanentsOf p1).isEmpty &&
    (gTbDone.player p1).library.back?.any (fun id => (gTbDone.object! id).name == crBear.name) &&
    (gTbDone.player p1).library[0]?.any (fun id => (gTbDone.object! id).name == crOgre.name)
  mustHold "p16_multiTopBot" multiTopBotOk &&
  mustHold "p16.block2.replay" (replayOk #[gTbDone])

#guard
  let dfcBack : CardDef := creature "P16B Back Wolf" ManaCost.empty #[.wolf] 4 4
  let dfcPlain : CardDef := {
    creature "P16B Front Human" (ManaCost.ofGeneric 2) #[.human] 2 2 with
    otherFace := some dfcBack
  }
  let dfcShock : CardDef := {
    dfcPlain with
    name := "P16B Shock Dfc"
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  -- (c) `mayTransformOnEnter` parity across unpaused and CR 616.1 paused entry (`afterMayTransform`):
  let mayTxEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.battlefield .controller) .put
      { mayTransformOnEnter := true }
  }
  let gTxUnp0 := insertObject g0 dfcPlain p0 (.hand p0)
  let gTxUnpP := gTxUnp0.applyEffect p0 mayTxEff #[]
  let gTxUnpAcc := mustApply gTxUnpP p0 .accept
  let gTxUnpDecl := mustApply gTxUnpP p0 .decline
  let gTxPau0 := insertObject g0 dfcShock p0 (.hand p0)
  let gTxPauRepl := gTxPau0.applyEffect p0 mayTxEff #[]
  let gTxPauP := mustApply gTxPauRepl p0 .decline -- enter tapped via CR 616.1 replacement
  let gTxPauAcc := mustApply gTxPauP p0 .accept
  let mayTransformParityOk :=
    (match gTxUnpP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gTxUnpAcc.pending == .none &&
    (gTxUnpAcc.permanentsOf p0).any (fun o => o.status.transformed && o.name == dfcBack.name) &&
    gTxUnpDecl.pending == .none &&
    (gTxUnpDecl.permanentsOf p0).any (fun o => !o.status.transformed && o.name == dfcPlain.name) &&
    (match gTxPauRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    (match gTxPauP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gTxPauAcc.pending == .none &&
    (gTxPauAcc.permanentsOf p0).any (fun o => o.status.transformed && o.status.tapped && o.name == dfcBack.name)
  mustHold "p16_mayTransformParity" mayTransformParityOk &&
  mustHold "p16.block2.replay" (replayOk #[gTxUnpAcc]) &&
  mustHold "p16.block2.replay" (replayOk #[gTxUnpDecl]) &&
  mustHold "p16.block2.replay" (replayOk #[gTxPauAcc])

#guard
  let crEtbLife : CardDef := {
    creature "P16B Medic" (ManaCost.ofGeneric 2) #[.cleric] 2 2 with
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 3)]
  }
  -- (d) Pause-safe `execAssimilateObjects` with ETB triggers for non-battlefield cards:
  let assimEff : Effect := {
    body := .permanent (.assimilate (.inZones (.graveyardOf .opponents) (.hasType .creature)) none false)
  }
  let gAss0 := insertObject (insertObject gExPauseSetup crEtbLife p1 (.graveyard p1)) crOgre p1 (.graveyard p1)
  let gAssUnp := (gAss0.applyEffect p0 assimEff #[]).receivePriority p0
  let gAssUnpRes := gAssUnp.resolveTop
  let gAssPau :=
    (gAss0.change (.pending (.chooseReplacement p0 #[exRidA, exRidB]))).applyEffect p0 assimEff #[]
  let gAssPauDone := (mustApply gAssPau p0 (.chooseReplacement exRidA)).receivePriority p0
  let gAssPauRes := gAssPauDone.resolveTop
  let assimilatePauseEtbOk :=
    gAssUnp.pending == .none &&
    (gAssUnp.permanentsOf p0).any (fun o => o.name == crEtbLife.name && o.status.plusOnePlusOne == 1 && gAssUnp.hasSubtype o .borg) &&
    (gAssUnp.permanentsOf p0).any (fun o => o.name == crOgre.name && o.status.plusOnePlusOne == 1 && gAssUnp.hasSubtype o .borg) &&
    gAssUnp.stack.size == 1 &&
    (gAssUnpRes.player p0).life == (gAss0.player p0).life + 3 &&
    gAssPau.pending == .chooseReplacement p0 #[exRidA, exRidB] &&
    gAssPauDone.pending == .none &&
    (gAssPauDone.permanentsOf p0).any (fun o => o.name == crEtbLife.name && o.status.plusOnePlusOne == 1 && gAssPauDone.hasSubtype o .borg) &&
    (gAssPauDone.permanentsOf p0).any (fun o => o.name == crOgre.name && o.status.plusOnePlusOne == 1 && gAssPauDone.hasSubtype o .borg) &&
    gAssPauDone.stack.size == 1 &&
    (gAssPauRes.player p0).life == (gAss0.player p0).life + 3
  mustHold "p16_assimilatePauseEtb" assimilatePauseEtbOk &&
  mustHold "p16.block2.replay" (replayOk #[gAssUnpRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gAssPauRes])

end Part28cG2


end Phase16Regressions

end Mtg.Engine.EventTests
