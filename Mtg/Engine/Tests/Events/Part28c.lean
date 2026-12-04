import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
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
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand miniAfterDraw p0
  let g3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
  let landA : CardDef := { name := "P16 Land A", types := #[.land], subtypes := #[.forest] }
  let landB : CardDef := { name := "P16 Land B", types := #[.land], subtypes := #[.island] }
  let landC : CardDef := { name := "P16 Land C", types := #[.land], subtypes := #[.mountain] }
  let shockLand : CardDef := {
    name := "P16 Shock Land", types := #[.land], subtypes := #[.plains]
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  let shockRelic3 : CardDef := {
    name := "P16 Shock Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact]
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  let crBear : CardDef := creature "P16 Green Bear" (ManaCost.ofColor .green) #[.bear] 2 2
  let crElf : CardDef := creature "P16 Elf" (ManaCost.ofColor .green) #[.elf] 2 2
  let crBorg : CardDef := {
    creature "P16 Borg Drone" (ManaCost.ofGeneric 2) #[.borg] 2 2 with
    types := #[.artifact, .creature]
  }
  let crOfficer : CardDef := creature "P16 Officer" (ManaCost.ofGeneric 1) #[.human, .officer] 2 2
  let crBig10 : CardDef := creature "P16 Titan" (ManaCost.ofGeneric 6) #[.giant] 10 10
  let crOgre : CardDef := creature "P16 Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3
  let instMv1 : CardDef := {
    name := "P16 Gain One", manaCost := ManaCost.ofColor .white, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sorcMv2 : CardDef := {
    name := "P16 Gain Two", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let sorcMv3 : CardDef := {
    name := "P16 Gain Three", manaCost := ManaCost.ofGeneric 3, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  let sorcMv4 : CardDef := {
    name := "P16 Gain Four", manaCost := ManaCost.ofGeneric 4, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 4 }
  }
  let greenSorc1 : CardDef := {
    name := "P16 Green Boon", manaCost := ManaCost.ofColor .green, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }

  -- 1. Live *The Borg Queen* (`exileWhileRevealing` + assimilate + missed cards on bottom random)
  --    plus general multi-player APNAP `exileWhileRevealing`.
  let gBq0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 theBorgQueen p0 p0)
      crOgre p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)
  let bqId := (gBq0.permanentsOf p0).find? (·.name == theBorgQueen.name) |>.get!.id
  let bqLib := (gBq0.player p1).library
  let bqOgreId := bqLib[bqLib.size - 3]!
  let bqLib0 := bqLib.size
  let gBqMid := gBq0.applyTriggeredAbility p0 theBorgQueen.triggeredAbilities[0]! (some bqId) #[.player p1]
  let gBqDone := (gBqMid.resolvePendingRandom (Rng.ofSeed 16)).2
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

  let mpExileEff : Effect := {
    body := .player (.inspectLibrary {
      source := .revealUntil (.matching .opponent .any) (.hasType .creature) (.const 1) true
      action := .moveAll (.battlefield .controller) {} (.all #[])
      rest := .bottomRandom
      chooser := .you
    })
  }
  let gMpEx0 :=
    insertObject (insertObject (insertObject (insertObject g3
      crBear p1 (.library p1)) instMv1 p1 (.library p1))
      crOgre p2 (.library p2)) sorcMv2 p2 (.library p2)
  let mpP1Lib0 := (gMpEx0.player p1).library.size
  let mpP2Lib0 := (gMpEx0.player p2).library.size
  let gMpExDone := gMpEx0.applyEffect p0 mpExileEff #[]
  let mpExileOk :=
    gMpExDone.pending == .none &&
    (gMpExDone.permanentsOf p0).any (·.name == crBear.name) &&
    (gMpExDone.permanentsOf p0).any (·.name == crOgre.name) &&
    !(gMpExDone.objects.any (·.zone == .exile)) &&
    (gMpExDone.player p1).library.size == mpP1Lib0 - 1 &&
    (gMpExDone.player p2).library.size == mpP2Lib0 - 1

  -- 2. Paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*:
  --    CR 616.1 ETB replacement pause must preserve bound `StepOutcome` for `.bindClose`.
  let gJhPause0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
      shockRelic3 p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)
  let jhPId := (gJhPause0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id
  let gJhPaused := gJhPause0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhPId) #[.player p1]
  let gJhAfterRepl := mustApply gJhPaused p0 .decline -- enter tapped
  let gJhResumed := (gJhAfterRepl.resolvePendingRandom (Rng.ofSeed 16)).2
  let jhoiraPausedOk :=
    (match gJhPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gJhResumed.pending == .none &&
    (gJhResumed.permanentsOf p0).any (fun o => o.name == shockRelic3.name && o.status.tapped) &&
    (gJhResumed.player p0).life == (gJhPause0.player p0).life - 3

  -- *Will Riker* paused on `shockLand` (plus second land `landB`): both lands enter,
  -- `.bindClose` captures both, and the `.stepBegins .end (.player .you)` delayed trigger
  -- ignores opponent's end step and sacrifices both at `p0`'s next end step!
  let gWrOppTurn0 :=
    insertObject (insertObject (insertObject (insertObject
      (addPermanent g0.startNextTurnAndBegin willRikerFirstInTheField p0 p0)
      landB p0 (.library p0)) instMv1 p0 (.library p0))
      shockLand p0 (.library p0)) sorcMv2 p0 (.library p0)
  let wrId := (gWrOppTurn0.permanentsOf p0).find? (·.name == willRikerFirstInTheField.name) |>.get!.id
  let gWrPaused := gWrOppTurn0.applyTriggeredAbility p0 willRikerFirstInTheField.triggeredAbilities[0]! (some wrId)
  let gWrAfterRepl := mustApply gWrPaused p0 .decline
  let gWrDone := (gWrAfterRepl.resolvePendingRandom (Rng.ofSeed 16)).2
  let gWrOppEnd := gWrDone.beginStep .end
  let gWrMyTurn := gWrOppEnd.startNextTurnAndBegin
  let gWrMyEnd := gWrMyTurn.beginStep .end
  let gWrSacDone := gWrMyEnd.resolveTop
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

  -- 3. Optional hand-put multi-count & enter modifiers:
  --    *Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, and *Chief Montgomery Scott*.
  let gArex0 :=
    insertObject (insertObject (insertObject (insertObject
      (addPermanent g0 ltArexEverAdapting p0 p0)
      landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)) crBear p0 (.hand p0)
  let arexId := (gArex0.permanentsOf p0).find? (·.name == ltArexEverAdapting.name) |>.get!.id
  let arexHandLands := ((gArex0.player p0).hand).filter fun id => (gArex0.object! id).name.startsWith "P16 Land"
  let gArexP := gArex0.applyTriggeredAbility p0 ltArexEverAdapting.triggeredAbilities[0]! (some arexId)
  let gArexPut2 := mustApply gArexP p0 (.choosePermanents #[arexHandLands[0]!, arexHandLands[1]!])
  let gArexDecl := mustApply gArexP p0 .decline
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

  -- *Starfleet Communicator*: 3 creatures equipped with Communicators → 2 OTHER equipped creatures →
  -- draws 2, prompts `up to 2` lands from hand tapped!
  let gComm0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent (addPermanent
        (addPermanent (addPermanent (addPermanent g0
          crBear p0 p0) crElf p0 p0) crOgre p0 p0)
          starfleetCommunicator p0 p0) starfleetCommunicator p0 p0) starfleetCommunicator p0 p0)
      landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)
  let commHosts := #[
    (gComm0.permanentsOf p0).find? (·.name == crBear.name) |>.get!,
    (gComm0.permanentsOf p0).find? (·.name == crElf.name) |>.get!,
    (gComm0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!
  ]
  let commEquips := (gComm0.permanentsOf p0).filter (·.name == starfleetCommunicator.name)
  let gCommEq :=
    ((gComm0.attachSourceTo commEquips[0]! commHosts[0]! (cause := some testCause)).attachSourceTo
      commEquips[1]! commHosts[1]! (cause := some testCause)).attachSourceTo
      commEquips[2]! commHosts[2]! (cause := some testCause)
  let commTrig := (gCommEq.triggeredAbilities (gCommEq.object! commHosts[0]!.id))[0]!
  let commHandBefore := (gCommEq.player p0).hand.size
  let commLandIds := ((gCommEq.player p0).hand).filter fun id => (gCommEq.object! id).name.startsWith "P16 Land"
  let gCommP := gCommEq.applyTriggeredAbility p0 commTrig (some commHosts[0]!.id)
  let gCommDone := mustApply gCommP p0 (.choosePermanents #[commLandIds[0]!, commLandIds[1]!])
  let starfleetCommOk :=
    (gCommP.player p0).hand.size == commHandBefore + 2 &&
    (match gCommP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gCommDone.pending == .none &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped)

  -- *Chief Montgomery Scott*: 2 `landA` + 1 `landB` + 1 `landC` = 3 differently named lands.
  -- Creature gets 3 +1/+1 counters (0 charge); Spacecraft gets 3 charge counters (0 +1/+1).
  let gScottBase :=
    insertObject (insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent
        (addPermanent g0 chiefMontgomeryScott p0 p0)
        landA p0 p0) landA p0 p0) landB p0 p0) landC p0 p0)
      crBear p0 (.hand p0)) uSSFarragutBoldExplorer p0 (.hand p0)
  let scottId := (gScottBase.permanentsOf p0).find? (·.name == chiefMontgomeryScott.name) |>.get!.id
  let scottBearHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == crBear.name) |>.get!
  let scottShipHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == uSSFarragutBoldExplorer.name) |>.get!
  let gScottP := gScottBase.applyUnifiedAbility p0 chiefMontgomeryScott.activatedAbilities[0]!.effect #[] (some scottId)
  let gScottCr := mustApply gScottP p0 (.choosePermanents #[scottBearHandId])
  let gScottShip := mustApply gScottP p0 (.choosePermanents #[scottShipHandId])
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

  -- 4. Live *Infinite Diversity* (CR 707.12 exiled copies + multi-cast + cease on finish)
  --    and *Q, Stacking the Deck* (CR 707.12 paid exiled copy + cease on decline).
  let gId0 :=
    insertObject (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crBorg p0 p0)
      instMv1 p0 (.graveyard p0)
  let idGyCard := (gId0.player p0).graveyard.back!
  let gIdP1 := gId0.applyEffect p0 infiniteDiversity.spellEffect.get! #[.card idGyCard]
  let idCopies :=
    match gIdP1.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
    | _ => #[]
  let gIdCast1 := mustApply gIdP1 p0 (.cast idCopies[0]!)
  let gIdCast2 := mustApply gIdCast1 p0 (.cast idCopies[1]!)
  let gIdDecl2 := mustApply gIdCast1 p0 .decline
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

  -- *Q, Stacking the Deck*: copy exiled nonland card, cast for mana or decline to cease copy.
  let qGrantedEff : Effect := {
    body := .bind ⟨0⟩
      (.stack (.copyStackObject .this (.const 1) false))
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩)
        { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := true }))
  }
  let gQ0 :=
    (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .green) 1 (cause := some testCause)
  let qExId := (gQ0.objects.filter (·.zone == .exile)).back!.id
  let gQP := gQ0.applyUnifiedAbility p0 qGrantedEff #[] (some qExId)
  let qCopyId :=
    match gQP.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQDecl := mustApply gQP p0 .decline
  let gQCast0 := mustApply gQP p0 (.cast qCopyId)
  let gQCast := mustApply gQCast0 p0 .pay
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

  -- 5. Live *Mosswort Bridge* (face-down exiled land + nonland at power ≥ 10, land-play limits),
  --    general `permSpec.condition?` (`castNow` + non-`castNow`), and resolution-cast payment modifiers.
  let gMbLandLow0 := insertObject (addPermanent g0 mosswortBridge p0 p0) landA p0 .exile none { faceDown := true }
  let mbId := (gMbLandLow0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id
  let mbExLandId := (gMbLandLow0.objects.filter (·.zone == .exile)).back!.id
  let gMbLandLow := gMbLandLow0.changeObject mbId (.pushLinkedExile mbExLandId)
  let gMbLowAct := gMbLandLow.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let gMbLandHigh := addPermanent gMbLandLow crBig10 p0 p0
  let gMbLandP := gMbLandHigh.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let gMbLandPlay := mustApply gMbLandP p0 (.playLand mbExLandId)
  let gMbLandChoose := mustApply gMbLandP p0 (.choosePermanents #[mbExLandId])
  let gMbLandOppP :=
    (addPermanent (gMbLandLow.startNextTurnAndBegin) crBig10 p0 p0).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let mbOppTurnLandErr := !(gMbLandOppP.apply p0 (.playLand mbExLandId)).isOk
  let gMbSpell0 :=
    insertObject (addPermanent (addPermanent g0 mosswortBridge p0 p0) crBig10 p0 p0)
      sorcMv4 p0 .exile none { faceDown := true }
  let mbSpellBridgeId := (gMbSpell0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id
  let mbExSpellId := (gMbSpell0.objects.filter (·.zone == .exile)).back!.id
  let gMbSpellP :=
    (gMbSpell0.changeObject mbSpellBridgeId (.pushLinkedExile mbExSpellId)).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbSpellBridgeId)
  let gMbSpellCast := mustApply gMbSpellP p0 (.cast mbExSpellId)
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

  -- General `permSpec.condition?` (artifact controlled) for both `castNow = true` and `castNow = false`:
  let artCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
  let artDef : CardDef := { name := "P16 Key Artifact", types := #[.artifact] }
  let condCastNowEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := true, castNow := true, condition? := some artCond })
  }
  let gCondNowNoArt := (insertObject g0 instMv1 p0 .exile).applyEffect p0 condCastNowEff #[]
  let gCondNowWithArt := (addPermanent (insertObject g0 instMv1 p0 .exile) artDef p0 p0).applyEffect p0 condCastNowEff #[]
  let condPermEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
      { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, condition? := some artCond } }
  }
  let gCondPermNoArt := (insertObject g0 instMv1 p0 (.hand p0)).applyEffect p0 condPermEff #[]
  let condPermExObj := (gCondPermNoArt.objects.filter (·.zone == .exile)).back!
  let gCondPermWithArt := addPermanent gCondPermNoArt artDef p0 p0
  -- Resolution-cast payment modifiers: `payLifeInsteadOfMana` (pays 2 life; rejected at 1 life)
  -- and `anyManaColor := true, extraGenericCost := 1` (pays `{1}{G}` with `{R}{R}`).
  let payLifeCastEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := false, payLifeInsteadOfMana := true, castNow := true })
  }
  let gPlCast0 := insertObject g0 sorcMv2 p0 .exile
  let plExId := (gPlCast0.objects.filter (·.zone == .exile)).back!.id
  let gPlCastP := gPlCast0.applyEffect p0 payLifeCastEff #[]
  let gPlCastProp := mustApply gPlCastP p0 (.cast plExId)
  let gPlCastDone := mustApply gPlCastProp p0 .pay
  let gPlCastLowP := (gPlCast0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeCastEff #[]
  let plCastLowErr := !(gPlCastLowP.apply p0 (.cast plExId)).isOk
  let anyTaxCastEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := false, anyManaColor := true, extraGenericCost := 1, castNow := true })
  }
  let gAtCast0 :=
    (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .red) 2 (cause := some testCause)
  let atExId := (gAtCast0.objects.filter (·.zone == .exile)).back!.id
  let gAtCastP := gAtCast0.applyEffect p0 anyTaxCastEff #[]
  let gAtCastProp := mustApply gAtCastP p0 (.cast atExId)
  let gAtCastPaid := mustApply gAtCastProp p0 .pay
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

  mustHold "p16_borgQueen" borgQueenOk &&
  mustHold "p16_mpExile" mpExileOk &&
  mustHold "p16_jhoiraPaused" jhoiraPausedOk &&
  mustHold "p16_willRikerPaused" willRikerPausedOk &&
  mustHold "p16_ltArex" ltArexOk &&
  mustHold "p16_starfleetComm" starfleetCommOk &&
  mustHold "p16_montgomeryScott" montgomeryScottOk &&
  mustHold "p16_infiniteDiversity" infiniteDiversityOk &&
  mustHold "p16_qCopy" qCopyOk &&
  mustHold "p16_mosswortBridge" mosswortBridgeOk &&
  mustHold "p16_condAndPayMods" condAndPayModsOk &&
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
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand miniAfterDraw p0
  let crBear : CardDef := creature "P16B Bear" (ManaCost.ofColor .green) #[.bear] 2 2
  let crOgre : CardDef := creature "P16B Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3
  let crBig5 : CardDef := creature "P16B Giant" (ManaCost.ofGeneric 4) #[.giant] 5 5
  let crEtbLife : CardDef := {
    creature "P16B Medic" (ManaCost.ofGeneric 2) #[.cleric] 2 2 with
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 3)]
  }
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
  let leyADef : CardDef := { name := "P16B LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P16B LeyB", types := #[.enchantment] }
  let mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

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

  -- 10. Pause-safety regressions:
  -- (a) Paused-exile `linkToSource` & `grantPlayPerm?` (`afterExileMove`):
  let gExPauseBase :=
    insertObject (addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0)
      crOgre p0 (.hand p0)
  let pLeyA := (gExPauseBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gExPauseBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let exSrcId := (gExPauseBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let exRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }
  let exRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }
  let gExPauseSetup :=
    (gExPauseBase.createEffect
      (.replacement {
        id := exRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := exRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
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
      (gExResumed.object! exSrcId).linkedExile.contains o.id &&
      gExResumed.mayPlayFromExile p0 o)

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

  mustHold "p16_wrathOfKhan" wrathOfKhanOk &&
  mustHold "p16_mcCoy" mcCoyOk &&
  mustHold "p16_farragut" farragutOk &&
  mustHold "p16_pausedExileMeta" pausedExileMetaOk &&
  mustHold "p16_multiTopBot" multiTopBotOk &&
  mustHold "p16_mayTransformParity" mayTransformParityOk &&
  mustHold "p16_assimilatePauseEtb" assimilatePauseEtbOk &&
  mustHold "p16.block2.replay" (replayOk #[
    gWokRes, gWokBoc2, gWokNextTurnBoc,
    gMcRet, gMcExEnd, gMcNextDied,
    gFarPut, gFarEndRes, gFarDrawRes,
    gExResumed, gTbDone, gTxUnpAcc, gTxUnpDecl, gTxPauAcc,
    gAssUnpRes, gAssPauRes
  ])

end Phase16Regressions

/-! ### Phase 17 Regressions: interactive `.addMana` (*Lotus Cobra*, *Qo'noS Quartermaster*,
*Culber and Stamets, Star-Crossed*, multi-player with restriction/riders/`damageYou`),
multi-player `.reveal` (*Alexander, Ship's Fool*, *Ambassador K'Ehleyr*, interactive `count?`),
multi-player `.shuffle` without clobbering, *Captain Kathryn Janeway* LKI/empty-target/pause-safe
multi-creature `.explore`, interactive *Mabel, Bitter Recluse* & *Dathon, His Heart Open*,
`choice?` on non-`.put` counter ops and `sbaPaused` `.double`, *H.M.S. Bounty, Unlikely Timeship*
extra-turn power-up legality vs. forbidden extra turns, interactive `.optional [.behold _]`,
`!cantSacrificeObject` in `.collectPlayersChoice` + cause-preserving inlined sacrifice-each-beast,
cancelled `.chooseBranch` / `.afterChoosePileSplitter` never executing branch 0,
`canDefaultCastCard` / `defaultChoiceAction` / `answerChooseObjects` / `Leaving` parity,
`.putFromHand` pause parity, `resumeTriggerModesAfterLeave` `facedDilemma`, and `replayOk` -/
section Phase17Regressions

-- Block 1: Defect #21 — interactive player/counter/behold/explore/extra-turn/sacrifice-each ops.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 17 regression guard failed: {label}"
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P17 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crOgre : CardDef := creature "P17 Ogre" (ManaCost.ofGeneric 5) #[.ogre] 5 5
  let crElf : CardDef := creature "P17 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  let crDragon : CardDef := creature "P17 Dragon" (ManaCost.ofGeneric 4) #[.dragon] 4 4
  let crWhale : CardDef := creature "P17 Whale" (ManaCost.ofGeneric 4) #[CardSubtype.ofOracleD "Whale"] 4 4
  let enchDef : CardDef := { name := "P17 Ench", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment] }

  -- 1. Interactive `.addMana` color prompts:
  -- (a) Live *Lotus Cobra*: Landfall prompts for color; choosing Blue (1) adds {U}, Red (3) adds {R}.
  let gCobra0 := addPermanent g0 lotusCobra p0 p0
  let cobraId := (gCobra0.permanentsOf p0).find? (·.name == lotusCobra.name) |>.get!.id
  let gCobraP := gCobra0.applyTriggeredAbility p0 lotusCobra.triggeredAbilities[0]! (some cobraId)
  let gCobraBlue := mustApply gCobraP p0 (.chooseMode 1)
  let gCobraRed := mustApply gCobraP p0 (.chooseMode 3)
  let cobraOk :=
    (match gCobraP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCobraBlue.player p0).manaPool.blue == 1 &&
    (gCobraBlue.player p0).manaPool.total == 1 &&
    (gCobraRed.player p0).manaPool.red == 1 &&
    (gCobraRed.player p0).manaPool.total == 1

  -- (b) Live *Qo'noS Quartermaster*: attack trigger prompts for color and preserves `dontLoseUntilEot` across `emptyManaPools`.
  let gQon0 := addPermanent g0 qonosQuartermaster p0 p0
  let qonId := (gQon0.permanentsOf p0).find? (·.name == qonosQuartermaster.name) |>.get!.id
  let gQonP := gQon0.applyTriggeredAbility p0 qonosQuartermaster.triggeredAbilities[0]! (some qonId)
  let gQonGreen := mustApply gQonP p0 (.chooseMode 4)
  let gQonAfterStep := gQonGreen.emptyManaPools
  let qonosOk :=
    (match gQonP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gQonGreen.player p0).manaPool.green == 1 &&
    (gQonAfterStep.player p0).manaPool.green == 1

  -- (c) Live *Culber and Stamets, Star-Crossed*: mode 1 ("Add two mana of any one color") prompts and adds {B}{B}.
  let gCul0 := addPermanent g0 culberAndStametsStarCrossed p0 p0
  let culObj := (gCul0.permanentsOf p0).find? (·.name == culberAndStametsStarCrossed.name) |>.get!
  let gCulStack := gCul0.putTriggeredAbilityOnStack p0 culObj culberAndStametsStarCrossed.triggeredAbilities[0]! "enters"
  let gCulMode1 := mustApply gCulStack p0 (.chooseMode 1)
  let gCulPrompt := gCulMode1.resolveTop
  let gCulBlack := mustApply gCulPrompt p0 (.chooseMode 2)
  let culberOk :=
    (match gCulPrompt.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCulBlack.player p0).manaPool.black == 2 &&
    (gCulBlack.player p0).manaPool.total == 2

  -- (d) Multi-player `.addMana` with restriction, riders, and `damageYou`: prompts p0 then p1.
  let multiManaEff : Effect := {
    body := .player (.addMana (.matching .anyPlayer .any) {
      spec := .oneOf .anyColor (.const 1)
      restriction := some .artifactSpell
      damageYou := 1
    })
  }
  let gMmP0 := g0.applyEffect p0 multiManaEff #[]
  let gMmP1 := mustApply gMmP0 p0 (.chooseMode 0) -- p0 picks white
  let gMmDone := mustApply gMmP1 p1 (.chooseMode 3) -- p1 picks red
  let multiManaOk :=
    (match gMmP0.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (match gMmP1.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p1 | _ => false) &&
    gMmDone.pending == .none &&
    (gMmDone.player p0).manaPool.restrictedEntries == #[(.colored .white, .artifactSpell)] &&
    (gMmDone.player p1).manaPool.restrictedEntries == #[(.colored .red, .artifactSpell)] &&
    (gMmDone.player p0).life == (g0.player p0).life - 1 &&
    (gMmDone.player p1).life == (g0.player p1).life - 1

  -- 2. Multi-player `.reveal`:
  -- (a) Live *Alexander, Ship's Fool*: 3 players reveal top card (MV 1, MV 5, MV 2), draw, and deal 5 damage to a random opponent.
  let gAlex0 :=
    insertObject
      (insertObject
        (insertObject (addPermanent g3 alexanderShipsFool p0 p0) crElf p0 (.library p0))
        crOgre p1 (.library p1))
      crBear p2 (.library p2)
  let alexId := (gAlex0.permanentsOf p0).find? (·.name == alexanderShipsFool.name) |>.get!.id
  let alexPreIdx := gAlex0.events.size
  let gAlexP := gAlex0.applyAbilityEffect p0 alexanderShipsFool.activatedAbilities[0]!.effect #[] (some alexId)
  let gAlexDone :=
    match gAlexP.pending with
    | .resolveRandom (.chooseIndex _) =>
      match gAlexP.supplyIndex 0 with
      | .ok g => g
      | .error e => panic! e
    | _ => gAlexP
  let alexRevPlayers :=
    (gAlexDone.events.extract alexPreIdx gAlexDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let alexOk :=
    alexRevPlayers == #[p0, p1, p2] &&
    (gAlexDone.player p0).hand.size == 1 &&
    (gAlexDone.player p1).hand.size == 1 &&
    (gAlexDone.player p2).hand.size == 1 &&
    ((gAlexDone.player p1).life == (gAlex0.player p1).life - 5 ||
     (gAlexDone.player p2).life == (gAlex0.player p2).life - 5)

  -- (b) Live *Ambassador K'Ehleyr*: 3 players (2 nonlands, 1 land) -> 3 per-player revealed events + 2 +1/+1 counters.
  let gKeh0 :=
    insertObject
      (insertObject
        (insertObject (addPermanent g3 ambassadorKehleyr p0 p0) crBear p0 (.library p0))
        forest p1 (.library p1))
      crElf p2 (.library p2)
  let kehId := (gKeh0.permanentsOf p0).find? (·.name == ambassadorKehleyr.name) |>.get!.id
  let kehPreIdx := gKeh0.events.size
  let gKehDone := gKeh0.applyTriggeredAbility p0 ambassadorKehleyr.triggeredAbilities[0]! (some kehId)
  let kehRevPlayers :=
    (gKehDone.events.extract kehPreIdx gKehDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let kehleyrOk :=
    kehRevPlayers == #[p0, p1, p2] &&
    (gKehDone.player p0).hand.size == 1 &&
    (gKehDone.player p1).hand.size == 1 &&
    (gKehDone.player p2).hand.size == 1 &&
    (gKehDone.object! kehId).status.plusOnePlusOne == 2

  -- (c) Interactive multi-player `count?` `.reveal` binds both chosen cards into enclosing `.bind`.
  let gRevInt0 :=
    insertObject (insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crElf p0 (.hand p0))
      crOgre p1 (.hand p1)) crDragon p1 (.hand p1)
  let p0H0 := (gRevInt0.player p0).hand[0]!
  let p1H0 := (gRevInt0.player p1).hand[0]!
  let multiRevIntEff : Effect := {
    body := .bind ⟨0⟩
      (.player (.reveal (.matching .anyPlayer .any) (.inZones .yourHand .anyObject) (some (.exact (.const 1)))))
      (.life (.gain .you (.count (.stepObjects ⟨0⟩))))
  }
  let gRevIntP0 := gRevInt0.applyEffect p0 multiRevIntEff #[]
  let gRevIntP1 := mustApply gRevIntP0 p0 (.choosePermanents #[p0H0])
  let gRevIntDone := mustApply gRevIntP1 p1 (.choosePermanents #[p1H0])
  let multiRevIntOk :=
    (match gRevIntP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gRevIntP1.pending with | .resolutionChoice q (.chooseObjects _) => q == p1 | _ => false) &&
    gRevIntDone.pending == .none &&
    (gRevIntDone.player p0).life == (gRevInt0.player p0).life + 2

  -- 3. Multi-player `.shuffle` without clobbering under `--norandom`:
  let gShuf0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g3
      crBear p0 (.library p0)) crElf p0 (.library p0))
      crBear p1 (.library p1)) crElf p1 (.library p1))
      crBear p2 (.library p2)) crElf p2 (.library p2)
  let shufPreIdx := gShuf0.events.size
  let gShufP0 := gShuf0.applyEffect p0 { body := .player (.shuffle (.matching .anyPlayer .any)) } #[]
  let gShufP1 := mustApply gShufP0 p0 (.supplyOrder #[])
  let gShufP2 := mustApply gShufP1 p1 (.supplyOrder #[])
  let gShufDone := mustApply gShufP2 p2 (.supplyOrder #[])
  let shufPlayers :=
    (gShufDone.events.extract shufPreIdx gShufDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.shuffled p _)) => some p | _ => none
  let multiShuffleOk :=
    gShufP0.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufP1.pending == .resolveRandom (.shuffleLibrary p1) &&
    gShufP2.pending == .resolveRandom (.shuffleLibrary p2) &&
    gShufDone.pending == .none &&
    shufPlayers == #[p0, p1, p2]

  -- 4. *Captain Kathryn Janeway* LKI `.triggerSubject` explore, empty non-self target no-op,
  --    and pause-safe multi-creature explore preserving `interpCause`:
  let gJan0 := insertObject (insertObject (addPermanent g0 captainKathrynJaneway p0 p0) crBear p0 (.hand p0)) crOgre p0 (.library p0)
  let janId := (gJan0.permanentsOf p0).find? (·.name == captainKathrynJaneway.name) |>.get!.id
  let bearHandId := (gJan0.player p0).hand.back!
  let (gJanEnt, entBearId) := gJan0.putOntoBattlefield bearHandId p0 (cause := some testCause)
  let gJanStack := gJanEnt.receivePriority p0
  let gJanDead := gJanStack.destroyPermanent (gJanStack.object! entBearId) (cause := some testCause)
  let gJanRes := gJanDead.resolveTop -- crBear dead, LKI explores -> nonland Ogre offers graveyard choice; Janeway gets 0 counters!
  let gJanDecl := mustApply gJanRes p0 .accept -- put revealed Ogre into graveyard
  -- Empty non-self target `.explore (.target 0)` does NOT fall back to `ctx.sourceId`:
  let gExpNoop0 := insertObject (addPermanent g0 crBear p0 p0) crOgre p0 (.library p0)
  let expSrcId := (gExpNoop0.permanentsOf p0)[0]!.id
  let gExpNoop := gExpNoop0.applyAbilityEffect p0 { body := .player (.explore (.target 0)) } #[] (some expSrcId)
  -- Pause-safe multi-creature explore preserving `interpCause` (`oneShotEffectId` + `sourceId`):
  let gMultiExp0 :=
    insertObject (insertObject (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
      crOgre p0 (.library p0)) crDragon p0 (.library p0)
  let multiExpSrcId := (gMultiExp0.permanentsOf p0)[0]!.id
  let multiExpPre := gMultiExp0.events.size
  let gMultiExpP1 := gMultiExp0.applyAbilityEffect p0
    { body := .bind ⟨0⟩
        (.player (.explore (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))
        .noop }
    #[] (some multiExpSrcId)
  let gMultiExpP2 := mustApply gMultiExpP1 p0 .accept
  let gMultiExpDone := mustApply gMultiExpP2 p0 .accept
  let multiExpRevCauses :=
    (gMultiExpDone.events.extract multiExpPre gMultiExpDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed _ _)) => e.cause? | _ => none
  let exploreOk :=
    (match gJanRes.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard _ (some _)) ..) => q == p0 | _ => false) &&
    (gJanDecl.object! janId).status.plusOnePlusOne == 0 &&
    (gJanDecl.player p0).graveyard.any (fun id => (gJanDecl.object! id).name == crOgre.name) &&
    gExpNoop.pending == .none &&
    (gExpNoop.object! expSrcId).status.plusOnePlusOne == 0 &&
    (match gMultiExpP1.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    (match gMultiExpP2.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    gMultiExpDone.pending == .none &&
    (gMultiExpDone.permanentsOf p0).all (·.status.plusOnePlusOne == 1) &&
    multiExpRevCauses.size == 2 &&
    multiExpRevCauses[0]! == multiExpRevCauses[1]! &&
    multiExpRevCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == multiExpSrcId && ctrl == p0 | _ => false)

  -- 5. Interactive counter modification:
  -- (a) Live *Mabel, Bitter Recluse*: choose count & distinct counter kinds, simultaneous removal,
  --     and rejecting under-`lo` `.decline`.
  let gMab0 := addPermanent (addPermanent g0 mabelBitterRecluse p0 p0) crBear p1 p1
  let mabId := (gMab0.permanentsOf p0).find? (·.name == mabelBitterRecluse.name) |>.get!.id
  let mabTgtId := (gMab0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let gMabCnt := (gMab0.recordPutCounters mabTgtId .plusOnePlusOne 2 (some p0)).recordPutCounters mabTgtId .charge 2 (some p0)
  let gMabP0 := gMabCnt.applyTriggeredAbility p0 mabelBitterRecluse.triggeredAbilities[0]! (some mabId) #[.permanent mabTgtId]
  let gMabP1 := mustApply gMabP0 p0 (.chooseMode 0) -- pick first kind
  let gMabP2 := mustApply gMabP1 p0 (.chooseMode 1) -- pick second kind
  let gMabDone := mustApply gMabP2 p0 .decline -- stop at 2 removed (of up to 3)
  let mabTgtObj := gMabDone.object! mabTgtId
  -- Mandatory `lo := 2` rejects `.decline` with fewer than 2 chosen:
  let gMandRem0 := gMabCnt.applyEffect p0
    { targets := .creature
      body := .permanent (.modifyCounters (.remove none (.exact (.const 2))) (.target 0)) }
    #[.permanent mabTgtId]
  let mandDeclineRejected := !(gMandRem0.apply p0 .decline).isOk

  -- (b) Live *Dathon, His Heart Open*: multi-kind `.putAnotherOfChosen` prompt.
  let gDat0 := addPermanent (addPermanent g0 dathonHisHeartOpen p0 p0) enchDef p0 p0
  let datId := (gDat0.permanentsOf p0).find? (·.name == dathonHisHeartOpen.name) |>.get!.id
  let datEnchId := (gDat0.permanentsOf p0).find? (·.name == enchDef.name) |>.get!.id
  let gDatCnt := (gDat0.recordPutCounters datEnchId .lore 1 (some p0)).recordPutCounters datEnchId .charge 1 (some p0)
  let gDatP := gDatCnt.applyAbilityEffect p0 dathonHisHeartOpen.activatedAbilities[0]!.effect #[.permanent datEnchId] (some datId)
  let datChargeIdx :=
    match gDatP.pending with
    | .resolutionChoice _ (.chooseOption (.counterModify _ ks (.putAnother _))) =>
      (ks.findIdx? (· == .charge)).getD 0
    | _ => 0
  let gDatDone := mustApply gDatP p0 (.chooseMode datChargeIdx)

  -- (c) `choice?` on non-`.put` counter op (`.remove`) and `sbaPaused` pause-safety on multi-kind `.double`.
  let gCntCh0 :=
    let g := addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0
    let bId := (g.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
    let eId := (g.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
    (g.recordPutCounters bId .plusOnePlusOne 1 (some p0)).recordPutCounters eId .plusOnePlusOne 1 (some p0)
  let cntChElfId := (gCntCh0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let gCntChP := gCntCh0.applyEffect p0
    { body := .permanent (.modifyCounters (.remove (some .plusOnePlusOne) (.exact (.const 1)))
        (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
        (choice? := some { count := .exact (.const 1) })) } #[]
  let gCntChDone := mustApply gCntChP p0 (.choosePermanents #[cntChElfId])
  -- `sbaPaused` multi-kind `.double`:
  let leyADef : CardDef := { name := "P17 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P17 LeyB", types := #[.enchantment] }
  let gDblBase := addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0
  let pLeyA := (gDblBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gDblBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dblId := (gDblBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let dblRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }
  let dblRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }
  let gDblSetup :=
    (((gDblBase.recordPutCounters dblId .plusOnePlusOne 2 (some p0)).recordPutCounters dblId .charge 3 (some p0)).createEffect
      (.replacement { id := dblRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
                      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement { id := dblRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
                      kind := .multiplyDamage none 2 }) (cause := some testCause)
  let gDblPaused :=
    (gDblSetup.change (.pending (.chooseReplacement p0 #[dblRidA, dblRidB]))).applyEffect p0
      { targets := .creature, body := .permanent (.modifyCounters (.double none) (.target 0)) }
      #[.permanent dblId]
  let gDblResumed := mustApply gDblPaused p0 (.chooseReplacement dblRidA)
  let counterOpsOk :=
    (match gMabP0.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.removeCounters 0 3 #[] _))) => q == p0 | _ => false) &&
    mabTgtObj.status.plusOnePlusOne == 1 &&
    mabTgtObj.status.charge == 1 &&
    mandDeclineRejected &&
    (match gDatP.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.putAnother _))) => q == p0 | _ => false) &&
    (gDatDone.object! datEnchId).status.charge == 2 &&
    (gDatDone.object! datEnchId).status.lore == 1 &&
    (match gCntChP.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (gCntChDone.object! cntChElfId).status.plusOnePlusOne == 0 &&
    gDblPaused.pending == .chooseReplacement p0 #[dblRidA, dblRidB] &&
    (gDblResumed.object! dblId).status.plusOnePlusOne == 4 &&
    (gDblResumed.object! dblId).status.charge == 6

  -- 6. *H.M.S. Bounty, Unlikely Timeship* extra-turn power-up legality vs. forbidden extra turn:
  let gBounty0 :=
    insertObject (addPermanent (addPermanent g0 hmsBountyUnlikelyTimeship p0 p0) crWhale p0 p0)
      crBear p0 (.library p0)
  let bountyId := (gBounty0.permanentsOf p0).find? (·.name == hmsBountyUnlikelyTimeship.name) |>.get!.id
  let gBounty8 := gBounty0.recordPutCounters bountyId .charge 8 (some p0)
  let bountyTrig := (gBounty8.triggeredAbilities (gBounty8.object! bountyId))[1]!
  let gBountyQueued := gBounty8.applyTriggeredAbility p0 bountyTrig (some bountyId)
  let gBountyExtra := gBountyQueued.startNextTurnAndBegin
  let gKangQueued := g0.applyEffect p0
    { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[]
  let gKangExtra := gKangQueued.startNextTurnAndBegin
  let extraTurnPowerUpOk :=
    gBountyExtra.activePlayer == p0 &&
    !gBountyExtra.powerUpsForbidden &&
    gKangExtra.activePlayer == p0 &&
    gKangExtra.powerUpsForbidden

  -- 7. Interactive `.optional [.behold _]`: choose permanent vs reveal hand card vs decline.
  let gBeh0 := insertObject (addPermanent g0 crDragon p0 p0) crDragon p0 (.hand p0)
  let behPermId := (gBeh0.permanentsOf p0).find? (·.name == crDragon.name) |>.get!.id
  let behHandId := (gBeh0.player p0).hand.back!
  let beholdEff : Effect := {
    body := .optional .you (some (CostSpec.ofItem (.behold .dragon)))
      (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)
  }
  let gBehP := gBeh0.applyEffect p0 beholdEff #[]
  let behPreIdx := gBehP.events.size
  let gBehPerm := mustApply gBehP p0 (.choosePermanents #[behPermId])
  let gBehHand := mustApply gBehP p0 (.choosePermanents #[behHandId])
  let gBehDecl := mustApply gBehP p0 .decline
  let behPermRevealed :=
    (gBehPerm.events.extract behPreIdx gBehPerm.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed ..)) => true | _ => false
  let behHandRevealed :=
    (gBehHand.events.extract behPreIdx gBehHand.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed p ids)) => p == p0 && ids == #[behHandId] | _ => false
  let beholdOk :=
    (match gBehP.pending with | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates == #[behPermId, behHandId] | _ => false) &&
    (gBehPerm.beheldQualities p0).contains .dragon &&
    !behPermRevealed &&
    (gBehPerm.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    (gBehHand.beheldQualities p0).contains .dragon &&
    behHandRevealed &&
    (gBehHand.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    !(gBehDecl.beheldQualities p0).contains .dragon &&
    (gBehDecl.player p0).life == (gBeh0.player p0).life + 3

  -- 8. `!g.cantSacrificeObject` in `.collectPlayersChoice (.sacrificeCreatures ...)` +
  --    cause-preserving inlined `isSacEachBeast` (`ctx.sourceId` & `ctx.oneShotEffectId`):
  let cantSacDef : CardDef := {
    crBear with
    name := "P17 CantSac Bear"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .creature)))]
  }
  let gNoSac0 := addPermanent (addPermanent g0 cantSacDef p0 p0) crBear p1 p1
  let noSacOppId := (gNoSac0.permanentsOf p1)[0]!.id
  let gNoSacP := gNoSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gNoSacDone := mustApply gNoSacP p1 (.choosePermanents #[noSacOppId])
  let gSacBeast0 := addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crOgre p1 p1
  let beastSrcId := (gSacBeast0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let beastSacId := (gSacBeast0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let beastOppId := (gSacBeast0.permanentsOf p1)[0]!.id
  let sacEachBeastEff : Effect := {
    body := .bind ⟨0⟩
      (.bind ⟨1⟩
        (.forEach (.eachPlayer .any) ⟨2⟩
          (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨2⟩))]))
            .graveyard .sacrifice
            { choice? := some { chooser := .player (.stepPlayers ⟨2⟩), count := .exact (.const 1) } }))
        (.ifCond (.exists (.filter (.stepObjects ⟨1⟩) (.controlledBy .you)))
          (.create (.tokens .you (.const 1) .beast44trample))
          .noop))
      .noop
  }
  let sbPreIdx := gSacBeast0.events.size
  let gSbP0 := gSacBeast0.applyAbilityEffect p0 sacEachBeastEff #[] (some beastSrcId)
  let gSbP1 := mustApply gSbP0 p0 (.choosePermanents #[beastSacId])
  let gSbDone := mustApply gSbP1 p1 (.choosePermanents #[beastOppId])
  let sbSacCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) => e.cause? | _ => none
  let sbTokCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.created _ _)) => e.cause? | _ => none
  let sacCollectOk :=
    (match gNoSacP.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[noSacOppId] | _ => false) &&
    gNoSacDone.pending == .none &&
    (gNoSacDone.permanentsOf p0).any (·.name == cantSacDef.name) &&
    (gNoSacDone.permanentsOf p1).isEmpty &&
    (match gSbP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gSbP1.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[beastOppId] | _ => false) &&
    gSbDone.pending == .none &&
    sbSacCauses.size == 2 &&
    sbSacCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false) &&
    sbTokCauses.size == 1 &&
    sbTokCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false)

  mustHold "p17_cobra" cobraOk &&
  mustHold "p17_qonos" qonosOk &&
  mustHold "p17_culber" culberOk &&
  mustHold "p17_multiMana" multiManaOk &&
  mustHold "p17_alexander" alexOk &&
  mustHold "p17_kehleyr" kehleyrOk &&
  mustHold "p17_multiRevInt" multiRevIntOk &&
  mustHold "p17_multiShuffle" multiShuffleOk &&
  mustHold "p17_explore" exploreOk &&
  mustHold "p17_counterOps" counterOpsOk &&
  mustHold "p17_extraTurnPowerUp" extraTurnPowerUpOk &&
  mustHold "p17_behold" beholdOk &&
  mustHold "p17_sacCollect" sacCollectOk &&
  mustHold "p17.block1.replay" (replayOk #[
    gCobraBlue, gCobraRed, gQonAfterStep, gCulBlack, gMmDone,
    gAlexDone, gKehDone, gRevIntDone, gShufDone,
    gJanDecl, gExpNoop, gMultiExpDone,
    gMabDone, gDatDone, gCntChDone, gDblResumed,
    gBountyExtra, gKangExtra, gBehPerm, gBehHand, gBehDecl,
    gNoSacDone, gSbDone
  ])

-- Block 2: Defect #22 — cancelled `.chooseBranch` / `.afterChoosePileSplitter`,
-- `canDefaultCastCard`, `defaultChoiceAction`, `answerChooseObjects`, `Leaving`,
-- `.putFromHand` pause parity, and `resumeTriggerModesAfterLeave` `facedDilemma`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 17 block 2 regression guard failed: {label}"
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P17B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crZero : CardDef := creature "P17B Zero" ManaCost.empty #[.kobold] 0 1
  let artDef : CardDef := { name := "P17B Relic", manaCost := ManaCost.ofGeneric 2, types := #[.artifact] }
  let eqDef : CardDef := { name := "P17B Sword", manaCost := ManaCost.ofGeneric 1, types := #[.artifact], subtypes := #[.equipment] }

  -- 9. Cancelled `.chooseBranch` and `.afterChoosePileSplitter` never execute branch 0:
  let gBrEmpty0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode")))
    ]
  let gBrEmptyDecl := mustApply gBrEmpty0 p0 .decline
  let gBrLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 (some p1)) #[0, 1] "choose a mode")))
    ]
  let gBrLeaveDone := gBrLeave0.concede p1
  let gSplitLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 2]
        stack := #[.afterChoosePileSplitter p0 #[] (.hand .owner) .graveyard testCause none]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.player #[p1] none "choose an opponent")))
    ]
  let gSplitLeaveDone := gSplitLeave0.concede p1
  let cancelBranchOk :=
    gBrEmptyDecl.pending == .none &&
    (gBrEmptyDecl.player p0).life == (g3.player p0).life &&
    gBrLeaveDone.pending == .none &&
    (gBrLeaveDone.player p0).life == (g3.player p0).life &&
    gSplitLeaveDone.pending == .none &&
    (gSplitLeaveDone.player p0).life == (g3.player p0).life + 2

  -- 10. `canDefaultCastCard` vs `validateResolutionCast` parity (`.multiFreeCopies` `isFree`,
  --     `castsLeft == 0`, negative `maxManaValue?`):
  let gCast0 := insertObject (insertObject g0 crBear p0 .exile) crZero p0 .exile
  let exBearId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crBear.name))[0]!.id
  let exZeroId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crZero.name))[0]!.id
  let freeCopiesSpec : ResolutionCastSpec := {
    eligible := #[exBearId], withoutPaying := false, cleanup := .multiFreeCopies 5 1
  }
  let zeroCastsLeftSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, cleanup := .multiFreeCopies 5 0
  }
  let negMvSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, maxManaValue? := some (-1)
  }
  let castParityOk :=
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution freeCopiesSpec) with | .cast id => id == exBearId | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution zeroCastsLeftSpec) with | .decline => true | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution negMvSpec) with | .decline => true | _ => false)

  -- 11. `defaultChoiceAction` & `Leaving` parity:
  -- (a) LKI `.createTokenCopy` candidate:
  let gLkiTok0 := addPermanent g0 crBear p0 p0
  let lkiSrcId := (gLkiTok0.permanentsOf p0)[0]!.id
  let (gLkiTok1, _) := gLkiTok0.move lkiSrcId .exile none (cause := some testCause)
  let lkiCopySpec : ObjectChoiceSpec := {
    candidates := #[lkiSrcId], prompt := "choose a creature to copy",
    policy := .range 1 1 false, defaultPick := .first 1,
    action := .createTokenCopy #[] 1 false false none #[] (some testCause) none #[]
  }
  let lkiTokOk :=
    match gLkiTok1.defaultChoiceAction p0 (.chooseObjects lkiCopySpec) with
    | .choosePermanents ids => ids == #[lkiSrcId]
    | _ => false

  -- (b) `.agentArtifactOrLastHand` respects `spec.candidates` and `!cantSacrificeObject`:
  let cantSacArtDef : CardDef := {
    artDef with
    name := "P17B Locked Relic"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .artifact)))]
  }
  let gArtHand0 := insertObject (insertObject (addPermanent g0 cantSacArtDef p0 p0) crBear p0 (.hand p0)) crZero p0 (.hand p0)
  let lockedArtId := (gArtHand0.permanentsOf p0)[0]!.id
  let handFirstId := (gArtHand0.player p0).hand[0]!
  let handLastId := (gArtHand0.player p0).hand[1]!
  let artHandSpec : ObjectChoiceSpec := {
    candidates := #[lockedArtId, handFirstId] -- excludes `handLastId`, and `lockedArtId` cannot be sacrificed
    prompt := "sacrifice an artifact or discard a card"
    policy := .range 1 1 false, defaultPick := .agentArtifactOrLastHand, action := .resumeInterp
  }
  let artHandOk :=
    (match gArtHand0.defaultChoiceAction p0 (.chooseObjects artHandSpec) (forAgent := true) with
     | .discard id => id == handFirstId
     | _ => false) &&
    handFirstId != handLastId

  -- (c) `.attackTarget` empty-opts fallback + `p != q` leave pruning of `remaining`:
  let gAtk0 := addPermanent (addPermanent g3 crBear p0 p0) crZero p1 p1
  let atk0Id := (gAtk0.permanentsOf p0)[0]!.id
  let atk1Id := (gAtk0.permanentsOf p1)[0]!.id
  let gAtkEmpty := gAtk0.defaultChoiceAction p0 (.chooseOption (.attackTarget #[atk0Id] false testCause))
  let gAtkMarked := (gAtk0.markAttacking atk0Id (some (.player p2))).markAttacking atk1Id (some (.player p2))
  let gAtkLeave :=
    (gAtkMarked.change (.pending (.resolutionChoice p0 (.chooseOption (.attackTarget #[atk1Id, atk0Id] false testCause))))).concede p1
  let atkTargetOk :=
    (match gAtkEmpty with | .decline => true | _ => false) &&
    (match gAtkLeave.pending with
     | .resolutionChoice q (.chooseOption (.attackTarget rem false _)) => q == p0 && rem == #[atk0Id]
     | _ => false)

  -- (d) `.canAttachTo` (`eq.attachedTo != some hostId` + `maxCount`) & `.agentAll` (`maxCount`):
  let gEq0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) eqDef p0 p0) eqDef p0 p0) eqDef p0 p0
  let hostId := (gEq0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eqs := ((gEq0.permanentsOf p0).filter (·.name == eqDef.name)).map (·.id)
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqs[0]!) (gEq0.object! hostId)
  let eqAttachSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "attach up to 1", policy := .range 0 1 true,
    defaultPick := .canAttachTo hostId, action := .attachEquipment hostId none true, liveZone? := some .battlefield
  }
  let agentAllSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "choose up to 2", policy := .range 0 2 true,
    defaultPick := .agentAll, action := .resumeInterp, liveZone? := some .battlefield
  }
  let attachAndAgentAllOk :=
    (match gEq1.defaultChoiceAction p0 (.chooseObjects eqAttachSpec) with
     | .choosePermanents ids => ids == #[eqs[1]!]
     | _ => false) &&
    (match gEq1.defaultChoiceAction p0 (.chooseObjects agentAllSpec) (forAgent := true) with
     | .choosePermanents ids => ids == #[eqs[0]!, eqs[1]!]
     | _ => false)

  -- (e) `.discardChain` multi-player leave `policy` recomputation + multi-card `.discardOrType`:
  let gDc0 := insertObject (insertObject (insertObject g3 crBear p1 (.hand p1)) crBear p1 (.hand p1)) crZero p2 (.hand p2)
  let p1Hand := (gDc0.player p1).hand
  let gDcP := (gDc0.changes #[.pendingDiscardsLeft 2, .discardCountPerPlayer 2]).change
    (.pending (.resolutionChoice p1 (.chooseObjects {
      candidates := p1Hand, prompt := "discard 2 cards", policy := .range 2 2 false,
      defaultPick := .first 2, action := .discardChain #[p2] false 0 "", liveZone? := some .hand
    })))
  let gDcLeave := gDcP.concede p1
  let gDot0 := insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crZero p0 (.hand p0)) crBear p0 (.hand p0)
  let dotH := (gDot0.player p0).hand
  let gDotP := (gDot0.change (.thirstDiscardsLeft 2)).change
    (.pending (.resolutionChoice p0 (.chooseObjects {
      candidates := dotH, prompt := "discard 2 cards unless artifact", policy := .discardOrType 2 .artifact,
      defaultPick := .first 2, action := .discardChain #[] false 0 "", liveZone? := some .hand
    })))
  let gDotDone := mustApply gDotP p0 (.choosePermanents #[dotH[0]!, dotH[1]!])
  let discardChainOk :=
    (match gDcLeave.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p2 && spec.policy == .range 1 1 false && spec.candidates.size == 1
     | _ => false) &&
    gDotDone.pending == .none &&
    (gDotDone.player p0).hand.size == 1 &&
    (gDotDone.player p0).graveyard.size == 2

  -- (f) `.orderObjects` exiled-card leave filtering (`onTop := false`) & generic `liveZone?`:
  let gOrd0 := insertObject (insertObject (insertObject g3 crBear p0 .exile) crZero p0 .exile) crBear p1 .exile
  let p0Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let p1Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p1)).map (·.id)
  let gOrdLeave :=
    (gOrd0.change (.pending (.resolutionChoice p0 (.orderObjects (p0Ex ++ p1Ex) (.library p0) "order" false)))).concede p1
  let gLz0 :=
    let (g, stObj) := g0.allocObject crBear p0 .stack (some p0)
    let (g, cmdObj) := g.allocObject crZero p0 .command (some p0)
    let (g, outObj) := g.allocObject artDef p0 (.outside p0) none
    let g := insertObject g eqDef p0 (.library p0)
    (g, stObj.id, cmdObj.id, outObj.id, (g.player p0).library.back!)
  let lzCheck (zk : ZoneKind) (id : ObjectId) : Bool :=
    gLz0.1.liveObjectCandidates p0 {
      candidates := #[id], prompt := "", policy := .range 1 1 false, action := .resumeInterp, liveZone? := some zk
    } == #[id]
  let orderAndLiveZoneOk :=
    (match gOrdLeave.pending with
     | .resolutionChoice q (.orderObjects ids _ _ false) => q == p0 && ids == p0Ex
     | _ => false) &&
    lzCheck .stack gLz0.2.1 &&
    lzCheck .command gLz0.2.2.1 &&
    lzCheck .outside gLz0.2.2.2.1 &&
    lzCheck .library gLz0.2.2.2.2

  -- (g) `.putFromHand` pause parity (`isArtifact` log + ETB triggers after CR 616.1 pause):
  let shockArtEtbDef : CardDef := {
    name := "P17B Shock Relic"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact]
    staticAbilities := #[.entersTappedUnlessPayLife 2]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 4)]
  }
  let gPut0 := insertObject g0 shockArtEtbDef p0 (.hand p0)
  let putHandId := (gPut0.player p0).hand.back!
  let gPutP := gPut0.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := #[putHandId], prompt := "may put an artifact from hand",
    policy := .range 0 1 true, action := .putFromHand false true, liveZone? := some .hand
  })))
  let gPutRepl := mustApply gPutP p0 (.choosePermanents #[putHandId])
  let gPutResumed := (mustApply gPutRepl p0 .decline).receivePriority p0
  let gPutResolved := gPutResumed.resolveTop
  let putFromHandPauseOk :=
    (match gPutRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gPutResumed.log.any (fun s => mentions s "puts P17B Shock Relic onto the battlefield") &&
    gPutResumed.stack.size == 1 &&
    (gPutResolved.player p0).life == (gPut0.player p0).life + 4

  -- (h) `PostStep.resumeTriggerModesAfterLeave` emits `GameEvent.facedDilemma`:
  let modalLeaveTrig : TriggeredAbility := {
    word := .when
    pattern := .thisEnters
    effect := {
      body := .chooseModes {
        minModes := .const 1, maxModes := .const 2
        modes := #[
          Effect.gainLife 2,
          { targets := .ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])) (.exact 1)
            body := .permanent (.setTapped (.target 0) true) }
        ]
      }
    }
  }
  let modalSrcDef : CardDef := { crBear with name := "P17B Modal Src", triggeredAbilities := #[modalLeaveTrig] }
  let gMod0 := addPermanent (addPermanent g3 modalSrcDef p0 p0) crBear p1 p1
  let modSrcObj := (gMod0.permanentsOf p0).find? (·.name == modalSrcDef.name) |>.get!
  let gModStack := gMod0.putTriggeredAbilityOnStack p0 modSrcObj modalLeaveTrig "enters"
  let gModCh0 := mustApply gModStack p0 (.chooseMode 0)
  let modPreIdx := gModCh0.events.size
  let gModAfterLeave := gModCh0.concede p1
  let resumeDilemmaOk :=
    (gModAfterLeave.events.extract modPreIdx gModAfterLeave.events.size).any fun e =>
      match e.change with | .rules (.player (.facedDilemma q)) => q == p0 | _ => false

  mustHold "p17_cancelBranch" cancelBranchOk &&
  mustHold "p17_castParity" castParityOk &&
  mustHold "p17_lkiTok" lkiTokOk &&
  mustHold "p17_artHand" artHandOk &&
  mustHold "p17_atkTarget" atkTargetOk &&
  mustHold "p17_attachAndAgentAll" attachAndAgentAllOk &&
  mustHold "p17_discardChain" discardChainOk &&
  mustHold "p17_orderAndLiveZone" orderAndLiveZoneOk &&
  mustHold "p17_putFromHandPause" putFromHandPauseOk &&
  mustHold "p17_resumeDilemma" resumeDilemmaOk &&
  mustHold "p17.block2.replay" (replayOk #[
    gBrEmptyDecl, gBrLeaveDone, gSplitLeaveDone,
    gAtkLeave, gDcLeave, gDotDone, gOrdLeave,
    gPutResolved, gModAfterLeave
  ])

end Phase17Regressions

/-! ### Phase 18 Regressions: live *De-evolve* (can still attack, preserves noncreature subtypes
via `.setAndKeepNoncreatureSubtypes`), `StaticCombatRule.cantBlockMatching`, *Galvanizing Tenor* /
*Martok, Hero of the Empire* Battlefront `upToX` target bounds, *Dominion Infiltration* `chosenX`
bounds, *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling,
mandatory 2nd-mode enforcement on `"Choose two —"` and Teamwork modal spells (plus optional
1-mode decline preservation), *Quark, Humble Proprietor* blocking Treasure additional-cost
sacrifices, *Reconnaissance Partition* counter-removal cost (unambiguous & multi-kind), *Q, Stacking
the Deck* exile-zone grant + activation + casting copy + priority auto-pass (including Suspend),
self-sacrificing & modal `keepUntilEot`, non-boast `exileManaSymbols?`, scoped/emblem
`powerUpActivationLimit`, `interveningIf?` mana triggers, timed/finite `.preventDamage` &
`.preventDamageToPlayer`, and `replayOk` -/
section Phase18Regressions

-- Block 1: Defect #23 — layer/combat, targeting, divided counters, modal & sacrifice casting.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 18 regression guard failed: {label}"
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P18 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crElf : CardDef := creature "P18 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  let crOgre : CardDef := creature "P18 Ogre" (ManaCost.ofGeneric 4) #[.ogre] 4 4

  -- 1. Live *De-evolve* (can still attack, cannot block, loses other creature types, keeps noncreature subtypes):
  let salamanderSub : CardSubtype := CardSubtype.ofOracleD "Salamander"
  let foodElfDef : CardDef :=
    { creature "P18 Food Elf" (ManaCost.ofGeneric 3) #[.food, .elf] 5 4 with
      types := #[.artifact, .creature] }
  let gDe0 := addPermanent (addPermanent g0 foodElfDef p0 p0) deEvolve p0 p0
  let hostObj0 := (gDe0.permanentsOf p0).find? (·.name == foodElfDef.name) |>.get!
  let deObj0 := (gDe0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!
  let gDe := gDe0.attachSourceTo deObj0 hostObj0 (cause := some testCause)
  let hostObj := gDe.object! hostObj0.id
  let gDeBlk0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) deEvolve p0 p0) foodElfDef p1 p1) crElf p1 p1
  let p0AtkId := ((gDeBlk0.permanentsOf p0).find? (·.name == crBear.name) |>.get!).id
  let deOnOpp := (gDeBlk0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!
  let oppHost := (gDeBlk0.permanentsOf p1).find? (·.name == foodElfDef.name) |>.get!
  let oppElfId := ((gDeBlk0.permanentsOf p1).find? (·.name == crElf.name) |>.get!).id
  let gDeBlk1 := gDeBlk0.attachSourceTo deOnOpp oppHost (cause := some testCause)
  let gDeOppAtk := mustApply (gDeBlk1.beginStep .declareAttackers) p0 (.declareAttackers #[p0AtkId] (some p1))
  let deAstKeepsNoncreature : Bool :=
    deEvolve.staticAbilities.any fun
      | .continuous _ _ mod =>
        mod.flatten.any fun
          | .modifyTypes tm => tm.mode == .setAndKeepNoncreatureSubtypes && tm.subtypes == #[salamanderSub]
          | _ => false
      | _ => false
  let deEvolveOk :=
    deAstKeepsNoncreature &&
    gDe.power hostObj == 1 &&
    gDe.toughness hostObj == 4 &&
    gDe.hasSubtype hostObj salamanderSub &&
    gDe.hasSubtype hostObj .food &&
    !gDe.hasSubtype hostObj .elf &&
    gDe.canAttack hostObj &&
    gDeOppAtk.canBlock (gDeOppAtk.object! oppElfId) (gDeOppAtk.object! p0AtkId) &&
    !gDeOppAtk.canBlock (gDeOppAtk.object! oppHost.id) (gDeOppAtk.object! p0AtkId)

  -- 2. `StaticCombatRule.cantBlockMatching` evaluated in `canBlock`:
  let redCreature : CardDef := creature "P18 Red Cr" (ManaCost.ofColor .red) #[.goblin] 2 2
  let blueCreature : CardDef := creature "P18 Blue Cr" (ManaCost.ofColor .blue) #[.merfolk] 2 2
  let greenCreature : CardDef := creature "P18 Green Cr" (ManaCost.ofColor .green) #[.elf] 2 2
  let cbmRuleDef : CardDef := {
    name := "P18 CantBlockMatching", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.combat (.cantBlockMatching
      (.all #[.hasType .creature, .hasColor (.literal .red)])
      (.all #[.hasType .creature, .hasColor (.literal .blue)])))]
  }
  let gCbm0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g0 cbmRuleDef p0 p0)
            blueCreature p0 p0)
          greenCreature p0 p0)
        redCreature p1 p1)
      greenCreature p1 p1
  let blueAtkId := ((gCbm0.permanentsOf p0).find? (·.name == blueCreature.name) |>.get!).id
  let greenAtkId := ((gCbm0.permanentsOf p0).find? (·.name == greenCreature.name) |>.get!).id
  let redBlkId := ((gCbm0.permanentsOf p1).find? (·.name == redCreature.name) |>.get!).id
  let greenBlkId := ((gCbm0.permanentsOf p1).find? (·.name == greenCreature.name) |>.get!).id
  let gCbm := mustApply (gCbm0.beginStep .declareAttackers) p0 (.declareAttackers #[blueAtkId, greenAtkId] (some p1))
  let cantBlockMatchingOk :=
    !gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! blueAtkId) &&
    gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! greenAtkId) &&
    gCbm.canBlock (gCbm.object! greenBlkId) (gCbm.object! blueAtkId)

  -- 3. Live *Galvanizing Tenor* and *Martok, Hero of the Empire* Battlefront `upToX` target bounds:
  let gTen0 :=
    addPermanent
      (addPermanent
        (addPermanent g3 galvanizingTenor p0 p0)
        crBear p1 p1)
      crElf p1 p1
  let tenId := (gTen0.permanentsOf p0).find? (·.name == galvanizingTenor.name) |>.get!.id
  let p1Cr1 := (gTen0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let p1Cr2 := (gTen0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let gTenAtk := mustApply (gTen0.beginStep .declareAttackers) p0 (.declareAttackers #[tenId] (some p1))
  let tenTrigObj := gTenAtk.objectAwaitingTargets.get!
  let gTenChosen := mustApply gTenAtk p0 (.target (.permanent p1Cr1))
  let gTenRes := gTenChosen.resolveTop
  let tenorOk :=
    gTenAtk.pending == .chooseTargets p0 &&
    gTenAtk.announcedTargetBounds tenTrigObj == (0, 1) &&
    fails (gTenAtk.apply p0 (.targets #[.permanent p1Cr1, .permanent p1Cr2])) &&
    (gTenRes.object! p1Cr1).status.goaded &&
    !(gTenRes.object! p1Cr2).status.goaded

  let gMar0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g3 martokHeroOfTheEmpire p0 p0)
          crBear p0 p0)
        crElf p0 p0)
      crOgre p0 p0
  let marBear := (gMar0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let marElf := (gMar0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let marOgre := (gMar0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gMarAtk := mustApply (gMar0.beginStep .declareAttackers) p0
    (.declareAttackers #[marBear, marElf] none #[some p1, some p2])
  let marTrigObj := gMarAtk.objectAwaitingTargets.get!
  let gMarChosen := mustApply gMarAtk p0 (.targets #[.permanent marBear, .permanent marOgre])
  let gMarRes := gMarChosen.resolveTop
  let martokOk :=
    gMarAtk.pending == .chooseTargets p0 &&
    gMarAtk.announcedTargetBounds marTrigObj == (0, 2) &&
    fails (gMarAtk.apply p0 (.targets #[.permanent marBear, .permanent marElf, .permanent marOgre])) &&
    (gMarRes.object! marBear).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marOgre).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marElf).status.plusOnePlusOne == 0

  -- 4. Live *Dominion Infiltration* `chosenX` bounds (`X = 2`, `X = 0`, and reversal when < X targets):
  let gDom0 :=
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent g0 crBear p1 p1)
          crElf p1 p1)
        crOgre p1 p1)
      dominionInfiltration p0 (.hand p0)).addMana p0 (.colored .red) 5 (cause := some testCause)
  let domId := (gDom0.player p0).hand.back!
  let d1 := (gDom0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let d2 := (gDom0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let d3 := (gDom0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let gDomCast := mustApply gDom0 p0 (.cast domId)
  let gDomX2 := mustApply gDomCast p0 (.chooseX 2)
  let domObjX2 := gDomX2.objectAwaitingTargets.get!
  let gDomT2 := mustApply gDomX2 p0 (.targets #[.permanent d1, .permanent d2])
  let gDomPaid := mustApply gDomT2 p0 .pay
  let gDomRes := gDomPaid.resolveTop
  let gDomX0 := mustApply gDomCast p0 (.chooseX 0)
  let domObjX0 := gDomX0.objectAwaitingTargets.get!
  let gDomX0Decl := mustApply gDomX0 p0 .decline
  -- With only 1 opponent creature, announcing X = 2 must reverse cleanly instead of accepting 0 targets.
  let gDomFew0 :=
    (insertObject (addPermanent g0 crBear p1 p1) dominionInfiltration p0 (.hand p0)).addMana
      p0 (.colored .red) 5 (cause := some testCause)
  let domFewId := (gDomFew0.player p0).hand.back!
  let gDomFewX2 := mustApply (mustApply gDomFew0 p0 (.cast domFewId)) p0 (.chooseX 2)
  let dominionOk :=
    gDomX2.pending == .chooseTargets p0 &&
    gDomX2.announcedTargetBounds domObjX2 == (2, 2) &&
    fails (gDomX2.apply p0 .decline) &&
    fails (gDomX2.apply p0 (.target (.permanent d1))) &&
    fails (gDomX2.apply p0 (.targets #[.permanent d1, .permanent d2, .permanent d3])) &&
    ((gDomRes.permanentsOf p0).filter (·.printed.isToken)).size == 2 &&
    gDomX0.pending == .chooseTargets p0 &&
    gDomX0.announcedTargetBounds domObjX0 == (0, 0) &&
    fails (gDomX0.apply p0 (.target (.permanent d1))) &&
    gDomX0Decl.pending == .activateManaAbilities p0 &&
    gDomFewX2.proposedSpell.isNone &&
    gDomFewX2.pending == .none &&
    (gDomFewX2.object! domFewId).zone == .hand p0

  -- 5. Live *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling:
  let gPe0 :=
    (insertObject
      (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
      pureEnergy p0 (.hand p0)).addMana p0 (.colored .white) 2 (cause := some testCause)
  let peId := (gPe0.player p0).hand.back!
  let peA := (gPe0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let peB := (gPe0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let gPeCast := mustApply gPe0 p0 (.cast peId)
  let gPeSplit := mustApply (mustApply gPeCast p0 (.divideDamage #[(.permanent peA, 1), (.permanent peB, 1)])) p0 .pay
  let gPeSplitRes := gPeSplit.resolveTop
  let gPeSingle := mustApply (mustApply gPeCast p0 (.target (.permanent peA))) p0 .pay
  let gPeSingleRes := gPeSingle.resolveTop
  -- Ruling 1115: target 0 (`peA`) leaves before resolution; target 1 (`peB`) still receives only 1 counter.
  let gPeIll := (gPeSplit.move peA .exile none (cause := some testCause)).1.resolveTop
  let pureEnergyOk :=
    gPeCast.pending == .chooseTargets p0 &&
    gPeCast.announcingDividedDamage &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 0), (.permanent peB, 2)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 1)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 2), (.permanent peB, 1)])) &&
    (gPeSplitRes.object! peA).status.plusOnePlusOne == 1 &&
    (gPeSplitRes.object! peB).status.plusOnePlusOne == 1 &&
    (gPeSingleRes.object! peA).status.plusOnePlusOne == 2 &&
    (gPeSingleRes.object! peB).status.plusOnePlusOne == 0 &&
    (gPeIll.object! peB).status.plusOnePlusOne == 1

  -- 6. Mandatory 2nd-mode enforcement ("Choose two —" and Teamwork) + optional 1-mode decline preservation:
  let gAus0 :=
    (insertObject g0 austereCommand p0 (.hand p0)).addMana p0 (.colored .white) 6 (cause := some testCause)
  let ausId := (gAus0.player p0).hand.back!
  let gAusM0 := mustApply (mustApply gAus0 p0 (.cast ausId)) p0 (.chooseMode 0)
  let gAusM1 := mustApply gAusM0 p0 (.chooseMode 1)
  -- Teamwork modal spell: `minModesFor` raises from 1 to 2 when teamwork is announced, and 1-mode decline fails.
  let twThreeModal : CardDef := {
    widowSBite with
    name := "P18 Teamwork Three"
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 1, maxModes := .const 1
          altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 3)
          modes := #[Effect.gainLife 1, Effect.gainLife 2, Effect.gainLife 3]
        }
      }
    }
  }
  let gTw0 :=
    (insertObject (addPermanent g0 crOgre p0 p0) twThreeModal p0 (.hand p0)).addMana
      p0 (.colored .black) 2 (cause := some testCause)
  let twId := (gTw0.player p0).hand.back!
  let twOgreId := (gTw0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gTwCast := mustApply gTw0 p0 (.cast twId)
  let twSpellId := gTwCast.proposedSpell.get!.spellId
  let twMinBefore := gTwCast.minModesFor p0 twThreeModal
  let gTwMode0 := mustApply gTwCast p0 (.chooseMode 0)
  let gTwWithTw :=
    ((gTwMode0.record (GameEvent.announced gTwMode0.turnNumber twSpellId (costs := #[.teamwork #[twOgreId]])
      (cause := some (.costPayment .teamwork p0 (some twSpellId))))).changeProposal (.teamworkPaid true)).change
      (.pending (.chooseMode p0))
  let twMinAfter := gTwWithTw.minModesFor p0 twThreeModal
  -- Optional "you may choose two instead" (*Flame of Anor* while controlling a Wizard): 1-mode decline still works!
  let wizDef : CardDef := creature "P18 Wizard" (ManaCost.ofGeneric 2) #[.wizard] 2 2
  let gFla0 :=
    (insertObject
      (addPermanent (addPermanent g0 wizDef p0 p0) crBear p1 p1)
      flameOfAnor p0 (.hand p0))
      |>.addMana p0 (.colored .blue) 2 (cause := some testCause)
      |>.addMana p0 (.colored .red) 1 (cause := some testCause)
  let flaId := (gFla0.player p0).hand.back!
  let gFlaCast := mustApply gFla0 p0 (.cast flaId)
  let gFlaM0 := mustApply gFlaCast p0 (.chooseMode 0)
  let gFlaDecl1 := mustApply gFlaM0 p0 .decline
  let modalEnforceOk :=
    gAusM0.pending == .chooseMode p0 &&
    fails (gAusM0.apply p0 .decline) &&
    gAusM1.pending == .activateManaAbilities p0 &&
    twMinBefore == 1 &&
    twMinAfter == 2 &&
    fails (gTwWithTw.apply p0 .decline) &&
    gFlaCast.maxModesFor p0 flameOfAnor == 2 &&
    gFlaCast.minModesFor p0 flameOfAnor == 1 &&
    gFlaM0.pending == .chooseMode p0 &&
    gFlaDecl1.pending == .chooseTargets p0

  -- 7. Live *Quark, Humble Proprietor* blocking Treasure additional-cost sacrifices:
  let gQk0 :=
    (insertObject
      (insertObject
        (addPermanent (addPermanent (addPermanent g0 quarkHumbleProprietor p0 p0) Game.treasureToken p0 p0) crBear p1 p1)
        improvisedClub p0 (.hand p0))
      stirUpTrouble p0 (.hand p0))
      |>.addMana p0 (.colored .red) 2 (cause := some testCause)
      |>.addMana p0 (.colored .black) 1 (cause := some testCause)
  let qkTreas := (gQk0.permanentsOf p0).find? (·.name == Game.treasureToken.name) |>.get!
  let qkQuark := (gQk0.permanentsOf p0).find? (·.name == quarkHumbleProprietor.name) |>.get!
  let clubId := (gQk0.player p0).hand[0]!
  let stirId := (gQk0.player p0).hand[1]!
  let qkChoicesNoSelf := gQk0.sacrificeCreatureOrArtifactChoices p0 qkQuark.id
  let artOnlyClub : CardDef :=
    fromOracle [
      "P18 Art Sac Spell",
      "{1}{R}",
      "Instant",
      "As an additional cost to cast this spell, sacrifice an artifact.",
      "P18 Art Sac Spell deals 4 damage to any target."
    ]
  let gQkArt := insertObject gQk0 artOnlyClub p0 (.hand p0)
  let artClubId := (gQkArt.player p0).hand.back!
  let artSacOrPay : CardDef :=
    fromOracle [
      "P18 Art Sac Or Pay",
      "{B}",
      "Sorcery",
      "As an additional cost to cast this spell, sacrifice an artifact or pay {4}.",
      "Destroy target creature."
    ]
  let gQkOrPay := insertObject gQk0 artSacOrPay p0 (.hand p0)
  let artOrPayId := (gQkOrPay.player p0).hand.back!
  let gQkOrPayRich := gQkOrPay.addMana p0 .colorless 4 (cause := some testCause)
  -- Casting *Improvised Club* with Quark + Treasure in play: trying to sacrifice Treasure must fail, Quark succeeds!
  let gClubCast := mustApply gQk0 p0 (.cast clubId)
  let gClubTgt := mustApply gClubCast p0 (.target (.player p1))
  let gClubPay := mustApply gClubTgt p0 .pay
  let quarkOk :=
    gQk0.cantSacrificeObject p0 qkTreas &&
    !gQk0.cantSacrificeObject p0 qkQuark &&
    qkChoicesNoSelf.isEmpty &&
    (gQkArt.mandatorySacrificeError? p0 artClubId artOnlyClub).isSome &&
    fails (gQkArt.apply p0 (.cast artClubId)) &&
    !gQkOrPay.canPayAnnouncedAdditionalWith p0 (gQkOrPay.object! artOrPayId)
      (fun _ _ c => (gQkOrPay.player p0).manaPool.canPay c {}) &&
    gQkOrPayRich.canPayAnnouncedAdditionalWith p0 (gQkOrPayRich.object! artOrPayId)
      (fun _ _ c => (gQkOrPayRich.player p0).manaPool.canPay c {}) &&
    fails (gClubPay.apply p0 (.sacrifice qkTreas.id)) &&
    !(fails (gClubPay.apply p0 (.sacrifice qkQuark.id))) &&
    (gQk0.findObject? stirId).isSome

  mustHold "p18_deEvolve" deEvolveOk &&
  mustHold "p18_cantBlockMatching" cantBlockMatchingOk &&
  mustHold "p18_tenor" tenorOk &&
  mustHold "p18_martok" martokOk &&
  mustHold "p18_dominionInfiltration" dominionOk &&
  mustHold "p18_pureEnergy" pureEnergyOk &&
  mustHold "p18_modalEnforce" modalEnforceOk &&
  mustHold "p18_quark" quarkOk &&
  mustHold "p18.block1.replay" (replayOk #[
    gDe, gDeOppAtk, gCbm, gTenRes, gMarRes, gDomRes, gDomX0Decl, gDomFewX2,
    gPeSplitRes, gPeSingleRes, gPeIll, gAusM1, gFlaDecl1, gClubPay
  ])

-- Block 2: Defect #24 — self counter-removal cost, exile-zone activation & priority,
-- ManaAbilities fixes, and timed/finite damage prevention.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 18 regression guard failed: {label}"
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let crBear : CardDef := creature "P18B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crElf : CardDef := creature "P18B Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

  -- 1. Live *Reconnaissance Partition* (`.removeCounters cnt none .self`):
  --    blocked at 0 counters, removes 1 charge counter unambiguously, prompts `.counterKinds` with 2 kinds.
  let gRp0 := addPermanent g0 reconnaissancePartition p0 p0
  let rpId := (gRp0.permanentsOf p0).find? (·.name == reconnaissancePartition.name) |>.get!.id
  let rpAb := (gRp0.activatedAbilitiesOf (gRp0.object! rpId))[0]!
  -- At 0 counters, cannot activate.
  let rpZeroBlocked :=
    !gRp0.canActivate p0 (gRp0.object! rpId) rpAb (idx? := some 0) &&
    fails (gRp0.apply p0 (.activate rpId 0))
  -- Add 2 charge counters -> activates unambiguously (mode 1: draw a card), removes 1 charge counter.
  let gRp2 :=
    insertObject (gRp0.putCountersCore rpId .charge 2 (cause := some testCause)) crBear p0 (.library p0)
  let gRpAct := mustApply gRp2 p0 (.activate rpId 0)
  let gRpDone := mustApply gRpAct p0 (.chooseMode 1)
  let gRpRes := gRpDone.resolveTop
  -- Add a +1/+1 counter alongside the charge counters -> activating opens `.counterKinds` prompt.
  let gRpMix := gRp2.putCountersCore rpId .plusOnePlusOne 1 (cause := some testCause)
  let gRpMixAct := mustApply gRpMix p0 (.activate rpId 0)
  let gRpMixPrompt := mustApply gRpMixAct p0 (.chooseMode 1)
  let gRpMixChosen := mustApply gRpMixPrompt p0 (.chooseMode 0)
  let rpPromptKindsOk : Bool :=
    match gRpMixPrompt.pending with
    | .resolutionChoice q (.payProposalCost sid (.counterKinds _ _ tid kinds _ _)) =>
      q == p0 && sid == rpId && tid == rpId &&
        kinds.contains .charge && kinds.contains .plusOnePlusOne
    | _ => false
  let rpOk :=
    rpZeroBlocked &&
    gRp2.canActivate p0 (gRp2.object! rpId) rpAb (idx? := some 0) &&
    gRpDone.pending == .none &&
    (gRpDone.object! rpId).status.charge == 1 &&
    (gRpDone.object! rpId).status.tapped &&
    (gRpRes.player p0).hand.size == 1 &&
    rpPromptKindsOk &&
    gRpMixChosen.pending == .none &&
    (gRpMixChosen.object! rpId).status.charge + (gRpMixChosen.object! rpId).status.plusOnePlusOne == 2

  -- 2. Live *Q, Stacking the Deck* exile-zone grant + activation + cast copy + priority auto-pass (incl. Suspend):
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gQ0 :=
    (insertObject
      (insertObject
        (addPermanent (clearLib g0 p0) qStackingTheDeck p0 p0)
        crBear p0 (.library p0))
      crElf p0 (.hand p0))
      |>.addMana p0 (.colored .green) 2 (cause := some testCause)
  let qId := (gQ0.permanentsOf p0).find? (·.name == qStackingTheDeck.name) |>.get!.id
  let handCardId := (gQ0.player p0).hand.back!
  let qTrig := qStackingTheDeck.triggeredAbilities[0]!
  let gQTrig0 := gQ0.applyTriggeredAbility p0 qTrig (some qId)
  let gQTrig :=
    match gQTrig0.pending with
    | .resolveRandom (.shuffleLibrary _) => mustApply gQTrig0 p0 (.supplyOrder #[])
    | _ => gQTrig0
  let qExBear? := (gQTrig.zoneObjects .exile).find? (·.name == crBear.name)
  let qExId := (qExBear?.map (·.id)).getD ⟨0⟩
  let qExAbs := match qExBear? with | some o => gQTrig.activatedAbilitiesOf o | none => #[]
  -- Remove `qId` and give `p0` an uncastable expensive card in hand so ONLY the exiled card's ability gives priority action!
  let bigUnplayable : CardDef := creature "P18B Big" (ManaCost.ofGeneric 9) #[.dragon] 9 9
  let gQPrio :=
    insertObject
      ((emptyHand ((gQTrig.move qId (.graveyard p0) none (cause := some testCause)).1) p0).emptyManaPools)
      bigUnplayable p0 (.hand p0)
  let gQPrioOppTurn := { gQPrio with activePlayer := p1 }
  -- Activate the exiled card's granted ability, exile `handCardId` from hand, resolve, and cast the copy!
  let gQAct0 := mustApply gQTrig p0 (.activate qExId 0)
  let gQAct1 := mustApply gQAct0 p0 (.choosePermanents #[handCardId])
  let gQRes := gQAct1.resolveTop
  let qCopyId :=
    match gQRes.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQCastCopy := mustApply (mustApply gQRes p0 (.cast qCopyId)) p0 .pay
  let gQCopyEntered := gQCastCopy.resolveTop
  -- `hasGameStatePriorityAction` detects affordable Suspend cards in hand (and returns false when unaffordable).
  let gSuspNoMana := insertObject g0 chronomanticEscape p0 (.hand p0)
  let gSuspWithMana := gSuspNoMana.addMana p0 (.colored .white) 3 (cause := some testCause)
  let qAndPriorityOk :=
    qExBear?.isSome &&
    qExAbs.size == 1 &&
    qExAbs[0]!.isFromExile &&
    gQPrio.hasGameStatePriorityAction p0 &&
    !gQPrioOppTurn.hasGameStatePriorityAction p0 &&
    gQAct1.pending == .none &&
    (gQAct1.findObject? handCardId).isNone &&
    (gQAct1.zoneObjects .exile).any (·.name == crElf.name) &&
    gQCopyEntered.pending == .none &&
    (gQCopyEntered.permanentsOf p0).any (·.name == crBear.name) &&
    !gSuspNoMana.hasGameStatePriorityAction p0 &&
    gSuspWithMana.hasGameStatePriorityAction p0

  -- 3. `ManaAbilities.lean` fixes:
  -- (a) Self-sacrificing and modal `keepUntilEot` mana abilities preserve mana through `emptyManaPools`:
  let sacKeepManaDef : CardDef := {
    name := "P18B Sac Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .player (.addMana .you {
        spec := .sequence #[(.colored .red, .const 2)]
        dontLoseUntilEot := true
      }) }
    }]
  }
  let modalKeepManaDef : CardDef := {
    name := "P18B Modal Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .chooseModes {
        minModes := .const 1, maxModes := .const 1
        modes := #[
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .green, .const 1)]
              dontLoseUntilEot := true
            }) },
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .blue, .const 1)]
              dontLoseUntilEot := false
            }) }
        ]
      } }
    }]
  }
  let gKm0 := addPermanent (addPermanent g0 sacKeepManaDef p0 p0) modalKeepManaDef p0 p0
  let kmSacId := (gKm0.permanentsOf p0).find? (·.name == sacKeepManaDef.name) |>.get!.id
  let kmModId := (gKm0.permanentsOf p0).find? (·.name == modalKeepManaDef.name) |>.get!.id
  let gKm1 := mustApply gKm0 p0 (.activateManaAbility kmSacId 0 #[.colored .red, .colored .red])
  let gKm2 := mustApply gKm1 p0 (.activateManaAbility kmModId 0 #[.colored .green])
  let gKmStep := gKm2.emptyManaPools
  let gKmEot := (gKm2.beginStep .cleanup).emptyManaPools
  let keepUntilEotOk :=
    (gKm1.findObject? kmSacId).isNone &&
    (gKm1.player p0).graveyard.any (fun id => (gKm1.object! id).name == sacKeepManaDef.name) &&
    (gKm2.findObject? kmModId).isNone &&
    (gKm2.player p0).graveyard.any (fun id => (gKm2.object! id).name == modalKeepManaDef.name) &&
    (gKmStep.player p0).manaPool.red == 2 &&
    (gKmStep.player p0).manaPool.green == 1 &&
    (gKmEot.player p0).manaPool.total == 0

  -- (b) Non-boast `exileManaSymbols?` abilities (non-mana and mana) activate without attacking and do not record `isBoast`:
  let nonBoastAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 15))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := Effect.gainLife 2
    tag? := none
  }
  let nonBoastManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 2))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
    tag? := none
  }
  let nonBoastSrcDef : CardDef := { crBear with name := "P18B NonBoast", activatedAbilities := #[nonBoastAb, nonBoastManaAb] }
  let blackCardDef : CardDef := {
    name := "P18B Black Card"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
    types := #[.sorcery]
  }
  let gNb0 := insertObject (addPermanent g0 nonBoastSrcDef p0 p0) blackCardDef p0 (.graveyard p0)
  let nbId := (gNb0.permanentsOf p0).find? (·.name == nonBoastSrcDef.name) |>.get!.id
  let nbGyId := (gNb0.player p0).graveyard.back!
  let nbPreIdx := gNb0.events.size
  let gNbAct := mustApply gNb0 p0 (.activate nbId 0)
  let gNbPaid := mustApply gNbAct p0 (.choosePermanents #[nbGyId])
  let gNbMana := mustApply gNb0 p0 (.activateManaAbility nbId 0 #[.colored .black] #[nbGyId])
  let nbRecordedBoast : Bool :=
    (gNbPaid.events.extract nbPreIdx gNbPaid.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated _ _ _ (.nonMana _ _ _ isBoast _ _))) => isBoast
      | _ => false
  let nonBoastOk :=
    gNb0.canActivate p0 (gNb0.object! nbId) nonBoastAb (idx? := some 0) &&
    gNbPaid.pending == .none &&
    (gNbPaid.findObject? nbGyId).isNone &&
    (gNbPaid.zoneObjects .exile).any (·.name == blackCardDef.name) &&
    !nbRecordedBoast &&
    (gNbMana.player p0).manaPool.black == 1

  -- (c) `powerUpActivationLimit` honors `ObjectFilter` scope and command-zone emblems:
  let heroDef : CardDef := creature "P18B Hero" (ManaCost.ofGeneric 2) #[.hero] 2 2
  let scopedPuDef : CardDef := {
    name := "P18B Hero PU Scope", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasSubtype (.literal .hero), .controlledBy .you] } 1))]
  }
  let emblemPuDef : CardDef := {
    name := "P18B PU Emblem", types := #[],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] } 1))]
  }
  let gPu0 := addPermanent (addPermanent (addPermanent g0 scopedPuDef p0 p0) heroDef p0 p0) crBear p0 p0
  let puHero := (gPu0.permanentsOf p0).find? (·.name == heroDef.name) |>.get!
  let puBear := (gPu0.permanentsOf p0).find? (·.name == crBear.name) |>.get!
  let gPuEmb := insertObject gPu0 emblemPuDef p0 .command
  let powerUpScopeOk :=
    gPu0.powerUpActivationLimit p0 (some puHero) == 2 &&
    gPu0.powerUpActivationLimit p0 (some puBear) == 1 &&
    gPuEmb.powerUpActivationLimit p0 (some puHero) == 3 &&
    gPuEmb.powerUpActivationLimit p0 (some puBear) == 2

  -- (d) `triggeredTapForManaUnits` honors `ab.interveningIf?`:
  let condTapManaTrig : TriggeredAbility := {
    word := .whenever
    pattern := .activateAbility .you (.hasType .land) (.tappedForMana none)
    interveningIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal .hero) } (.const 1)))
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
  }
  let condManaEnchDef : CardDef := {
    name := "P18B Cond Mana Trig", types := #[.enchantment],
    triggeredAbilities := #[condTapManaTrig]
  }
  let gTmNoHero := addPermanent (addPermanent g0 condManaEnchDef p0 p0) forest p0 p0
  let tmForestNo := (gTmNoHero.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gTmTapNo := mustApply gTmNoHero p0 (.tapForMana tmForestNo (.colored .green))
  let gTmWithHero := addPermanent gTmNoHero heroDef p0 p0
  let gTmTapYes := mustApply gTmWithHero p0 (.tapForMana tmForestNo (.colored .green))
  let triggeredManaIfOk :=
    (gTmTapNo.player p0).manaPool.green == 1 &&
    (gTmTapYes.player p0).manaPool.green == 2

  -- 4. Timed (`.untilEndOfTurn`) and finite (`some (.const 3)`) `.preventDamage` & `.preventDamageToPlayer`:
  let gPrev0 := addPermanent (addPermanent g0 crBear p0 p0) crBear p1 p1
  let p0BearId := (gPrev0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let p1BearId := (gPrev0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  -- (a) Timed `.untilEndOfTurn` prevent all damage from `p1Bear`: prevents this turn, expires at end of turn!
  let timedPrevEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn
      (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) none))
  }
  let gPrevTimed := gPrev0.applyEffect p0 timedPrevEff #[.permanent p1BearId]
  let gPrevBlocked := gPrevTimed.dealDamageToPlayer p0 3 (source := some (gPrevTimed.object! p1BearId))
    (cause := some testCause)
  let gPrevAfterEot := gPrevTimed.expireMatching (·.duration.endsAtCleanup)
  let gPrevDeals := gPrevAfterEot.dealDamageToPlayer p0 3 (source := some (gPrevAfterEot.object! p1BearId))
    (cause := some testCause)
  -- (b) Finite 3-damage shield on `p0Bear`: first 2 prevented (1 left), next 2 prevents 1 & marks 1 (0 left), next 1 marks 1!
  let finitePermEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 3))))
  }
  let gFinP0 := gPrev0.applyUnifiedAbility p0 finitePermEff #[] (some p0BearId)
  let gFinP1 := gFinP0.dealDamageFrom "Shock" (gFinP0.object! p0BearId) 2 (cause := some testCause)
  let gFinP2 := gFinP1.dealDamageFrom "Shock" (gFinP1.object! p0BearId) 2 (cause := some testCause)
  let gFinP3 := gFinP2.dealDamageFrom "Ping" (gFinP2.object! p0BearId) 1 (cause := some testCause)
  let gFinPEot := gFinP1.expireMatching (·.duration.endsAtCleanup)
  let gFinPAfterEot := gFinPEot.dealDamageFrom "Ping" (gFinPEot.object! p0BearId) 1 (cause := some testCause)
  -- (c) Finite 3-damage shield on player `p0`: prevents 2, then prevents 1 of next 2 (takes 1), then exhausted!
  let finitePlayerEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you (some (.const 3))))
  }
  let gFinPl0 := gPrev0.applyEffect p0 finitePlayerEff #[]
  let gFinPl1 := gFinPl0.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl2 := gFinPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl3 := gFinPl2.dealDamageToPlayer p0 2 (cause := some testCause)
  -- (d) CR 616.1 choice between two finite permanent shields (`.untilEndOfTurn` vs `.indefinite`):
  let finitePerm2Eot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 2))))
  }
  let finitePerm2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamage .self (some (.const 2))))
  }
  let gTwoSh0 := gPrev0.applyUnifiedAbility p0 finitePerm2Eot #[] (some p0BearId)
  let eotShieldEid := gTwoSh0.activeEffects.back!.1
  let gTwoSh1 := gTwoSh0.applyUnifiedAbility p0 finitePerm2Perm #[] (some p0BearId)
  let permShieldEid := gTwoSh1.activeEffects.back!.1
  let gTwoShPrompt := gTwoSh1.dealDamageFrom "Shock" (gTwoSh1.object! p0BearId) 2 (cause := some testCause)
  let (twoShPromptOk, idEotSh?, idPermSh?) :=
    match gTwoShPrompt.pending with
    | .chooseReplacement chooser choices =>
      let eotId? := choices.find? (fun (c : ReplacementId) => c.effectId == some eotShieldEid)
      let permId? := choices.find? (fun (c : ReplacementId) => c.effectId == some permShieldEid)
      (chooser == p0 && choices.size == 2 && eotId?.isSome && permId?.isSome, eotId?, permId?)
    | _ => (false, none, none)
  let gPickEot1 :=
    match idEotSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickEot2 := (gPickEot1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickEot1.object! p0BearId) 2 (cause := some testCause)
  let gPickPerm1 :=
    match idPermSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickPerm2 := (gPickPerm1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickPerm1.object! p0BearId) 2 (cause := some testCause)
  -- (e) CR 616.1 choice between finite player shield (`.indefinite`) and prevent-all player effect (`.untilEndOfTurn`):
  let finitePl2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamageToPlayer .you (some (.const 2))))
  }
  let preventAllPlEot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you none))
  }
  let gMixPl0 := gPrev0.applyEffect p0 finitePl2Perm #[]
  let finPlEid := gMixPl0.activeEffects.back!.1
  let gMixPl1 := gMixPl0.applyEffect p0 preventAllPlEot #[]
  let gMixPlPrompt := gMixPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let (mixPlPromptOk, idFinPl?, idAllPl?) :=
    match gMixPlPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some finPlEid)
      let allId? := choices.find? (fun (c : ReplacementId) => c.kind == .preventAllDamageToPlayer && c.effectId.isNone)
      (chooser == p0 && choices.size == 2 && finId?.isSome && allId?.isSome, finId?, allId?)
    | _ => (false, none, none)
  let gMixPickAll :=
    match idAllPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickAllAfter := (gMixPickAll.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMixPickFin :=
    match idFinPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickFinAfter := (gMixPickFin.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  -- (f) CR 616.1 choice between finite permanent shield (2) and `multiplyDamage` (x2) on 3 damage:
  let gMulSh0 := gPrev0.applyUnifiedAbility p0 finitePerm2Eot #[] (some p0BearId)
  let mulFinEid := gMulSh0.activeEffects.back!.1
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some p1BearId }
  let gMulSh1 := gMulSh0.createEffect (.replacement {
    id := idMulDmg
    source := some p1BearId
    controller := some p1
    affectedPlayer := p0
    kind := .multiplyDamage none 2
  }) (cause := some testCause)
  let gMulPrompt := gMulSh1.dealDamageFrom "Bolt" (gMulSh1.object! p0BearId) 3 (cause := some testCause)
  let (mulPromptOk, idMulFin?) :=
    match gMulPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some mulFinEid)
      (chooser == p0 && choices.size == 2 && finId?.isSome && choices.contains idMulDmg, finId?)
    | _ => (false, none)
  let gMulPickFin :=
    match idMulFin? with
    | some cid => mustApply gMulPrompt p0 (.chooseReplacement cid)
    | none => gMulPrompt
  let gMulPickMul := mustApply gMulPrompt p0 (.chooseReplacement idMulDmg)
  let prevOk :=
    (gPrevBlocked.player p0).life == (gPrev0.player p0).life &&
    (gPrevDeals.player p0).life == (gPrev0.player p0).life - 3 &&
    (gFinP1.object! p0BearId).status.damage == 0 &&
    (gFinP2.object! p0BearId).status.damage == 1 &&
    (gFinP3.object! p0BearId).status.damage == 2 &&
    (gFinPAfterEot.object! p0BearId).status.damage == 1 &&
    (gFinPl1.player p0).life == (gPrev0.player p0).life &&
    (gFinPl2.player p0).life == (gPrev0.player p0).life - 1 &&
    (gFinPl3.player p0).life == (gPrev0.player p0).life - 3 &&
    twoShPromptOk &&
    (gPickEot1.object! p0BearId).status.damage == 0 &&
    (gPickEot2.object! p0BearId).status.damage == 0 &&
    (gPickPerm1.object! p0BearId).status.damage == 0 &&
    (gPickPerm2.object! p0BearId).status.damage == 2 &&
    mixPlPromptOk &&
    (gMixPickAllAfter.player p0).life == (gPrev0.player p0).life &&
    (gMixPickFinAfter.player p0).life == (gPrev0.player p0).life - 2 &&
    mulPromptOk &&
    (gMulPickFin.object! p0BearId).status.damage == 2 &&
    (gMulPickMul.object! p0BearId).status.damage == 4

  mustHold "p18_reconPartition" rpOk &&
  mustHold "p18_qAndPriority" qAndPriorityOk &&
  mustHold "p18_keepUntilEot" keepUntilEotOk &&
  mustHold "p18_nonBoast" nonBoastOk &&
  mustHold "p18_powerUpScope" powerUpScopeOk &&
  mustHold "p18_triggeredManaIf" triggeredManaIfOk &&
  mustHold "p18_preventDamage" prevOk &&
  mustHold "p18.block2.replay" (replayOk #[
    gRpRes, gRpMixChosen, gQCopyEntered, gKmStep, gKmEot,
    gNbPaid, gTmTapNo, gTmTapYes, gPrevBlocked, gPrevDeals,
    gFinP3, gFinPAfterEot, gFinPl3, gPickEot2, gPickPerm2,
    gMixPickAllAfter, gMixPickFinAfter, gMulPickFin, gMulPickMul
  ])

end Phase18Regressions

/-! ### Phase 19: Live-Catalog Silent Parser Drops, Trigger `eventAmount`, & CR 608.2c Regressions -/
section Phase19Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain
  let g0 := g0.change (.priority p0)
  let bear : CardDef := creature "P19 Bear" ManaCost.empty #[.bear] 2 2
  let boltDef : CardDef := {
    name := "P19 Bolt", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 1 } }
  }
  let plainsDef : CardDef := { name := "P19 Plains", types := #[.land], subtypes := #[.plains] }

  -- 1. Live `Catalog.cloakAndDaggerEntwined`:
  --    (a) Cross-slot targeting legality (opponent slot 0 + up-to-1 creature they control slot 1)
  --    (b) Exiling nonland hand card & returning to hand when Cloak and Dagger leaves (Ruling 586)
  --    (c) Exiling chosen creature & returning to battlefield when Cloak and Dagger leaves (Ruling 586) + decline
  --    (d) Ruling 485: Cloak and Dagger leaves before resolution -> still reveals hand, exiles nothing
  --    (e) Ruling 556: chosen creature changes control -> illegal slot 1, hand reveal + hand exile still work
  --    (f) Ruling 577: opponent gains hexproof -> illegal slot 0 (no reveal, no hand exile), creature exile still works
  let g3 := g0.change (.addPlayer { id := p2, name := "P19 Third" })
  let gCd0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.cloakAndDaggerEntwined p0 p0)
      bear p1 p1) (creature "P19 P2Bear" ManaCost.empty #[.bear] 2 2) p2 p2)
      (creature "P19 P0Bear" ManaCost.empty #[.bear] 2 2) p0 p0
  let gCd0 := insertObject (insertObject gCd0 boltDef p1 (.hand p1)) plainsDef p1 (.hand p1)
  let cdId := (gCd0.permanentsOf p0).find? (·.name == Catalog.cloakAndDaggerEntwined.name) |>.get!.id
  let p1BearId := (gCd0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let p2BearId := (gCd0.permanentsOf p2).find? (·.name == "P19 P2Bear") |>.get!.id
  let p0BearId := (gCd0.permanentsOf p0).find? (·.name == "P19 P0Bear") |>.get!.id
  let p1BoltId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let p1PlainsId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Plains")) |>.get!
  let cdAb := Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!
  let cdSpec := cdAb.effect.targets
  let slot1ForP1 := gCd0.legalTargetsForSlot p0 cdSpec.slots[1]! (some cdId) none #[#[.player p1]]
  let cdTargetLegalityOk :=
    slot1ForP1.contains (.permanent p1BearId) &&
    !slot1ForP1.contains (.permanent p2BearId) &&
    !slot1ForP1.contains (.permanent p0BearId)
  -- (b)/(c) Normal resolution: hand revealed, single `.chooseObjects` offers nonland hand card + chosen creature (not land)
  let gCdPrompt := gCd0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCands :=
    match gCdPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdExHand := mustApply gCdPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdRetHand := (gCdExHand.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdExCrea := mustApply gCdPrompt p0 (.choosePermanents #[p1BearId])
  let gCdRetCrea := (gCdExCrea.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdDecline := mustApply gCdPrompt p0 .decline
  -- (d) Ruling 485: Cloak and Dagger leaves before resolution -> still reveals hand, no prompt, nothing exiled
  let gCdLeft0 := (gCd0.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdLeftRes := gCdLeft0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  -- (e) Ruling 556: chosen creature changes control to p2 before resolution -> only nonland hand card offered
  let gCdCtrl0 := gCd0.createEffect (.layered (.objects #[p1BearId]) (.control p2) .indefinite) (cause := some testCause)
  let gCdCtrlPrompt := gCdCtrl0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCtrlCands :=
    match gCdCtrlPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdCtrlDone := mustApply gCdCtrlPrompt p0 (.choosePermanents #[p1BoltId])
  -- (f) Ruling 577: opponent gains hexproof before resolution -> no reveal, only chosen creature offered
  let gCdHex0 := gCd0.createEffect (.playerRule p1 (.hexproof none) .untilEndOfTurn) (cause := some testCause)
  let gCdHexPreRev := gCdHex0.events.size
  let gCdHexPrompt := gCdHex0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdHexCands :=
    match gCdHexPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let cdHexRevealed := (gCdHexPrompt.events.extract gCdHexPreRev gCdHexPrompt.events.size).any fun e =>
    match e.change with | .rules (.player (.revealed _ _)) => true | _ => false
  let gCdHexDone := mustApply gCdHexPrompt p0 (.choosePermanents #[p1BearId])
  let cloakAndDaggerOk :=
    cdTargetLegalityOk &&
    cdCands.contains p1BoltId && cdCands.contains p1BearId && !cdCands.contains p1PlainsId &&
    gCdExHand.pending == .none &&
    (gCdExHand.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    (gCdRetHand.player p1).hand.any (fun id => (gCdRetHand.findObject? id).any (·.name == "P19 Bolt")) &&
    gCdExCrea.pending == .none &&
    (gCdExCrea.followMovedToZone? p1BearId (· == .exile)).isSome &&
    (gCdRetCrea.permanentsOf p1).any (·.name == "P19 Bear") &&
    gCdDecline.pending == .none &&
    (gCdDecline.player p1).hand.contains p1BoltId &&
    (gCdDecline.findObject? p1BearId).any (·.isOnBattlefield) &&
    gCdLeftRes.pending == .none &&
    (gCdLeftRes.player p1).hand.contains p1BoltId &&
    (gCdLeftRes.findObject? p1BearId).any (·.isOnBattlefield) &&
    (gCdLeftRes.log.any (·.contains "reveals their hand")) &&
    cdCtrlCands == #[p1BoltId] &&
    (gCdCtrlDone.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    !cdHexRevealed &&
    cdHexCands == #[p1BearId] &&
    (gCdHexDone.followMovedToZone? p1BearId (· == .exile)).isSome

  -- 2. Live `Catalog.namorTheSubMariner`:
  --    2-blue noncreature spell -> 2 Merfolk tokens; red noncreature spell -> no trigger;
  --    blue creature spell -> no trigger; countering the blue spell still resolves Namor's trigger (Ruling 612).
  let blue2Spell : CardDef := {
    name := "P19 Blue2", manaCost := { symbols := #[.colored .blue, .colored .blue] }, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let blueCrea : CardDef := creature "P19 BlueCrea" { symbols := #[.colored .blue, .colored .blue] } #[.merfolk] 2 2
  let redSpell : CardDef := {
    name := "P19 Red1", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gNamBase := addPermanent g0 Catalog.namorTheSubMariner p0 p0
  let gNamBlue0 :=
    (insertObject gNamBase blue2Spell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamBlueCast := mustApply (mustApply gNamBlue0 p0 (.cast (gNamBlue0.player p0).hand.back!)) p0 .pay
  -- Stack has [blue2Spell, Namor trigger]. Resolve Namor trigger first (normal):
  let gNamBlueRes := mustApply (mustApply gNamBlueCast p0 .pass) p1 .pass
  let namBlueToks := (gNamBlueRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Ruling 612: counter blue2Spell while Namor trigger is still on stack -> Namor trigger STILL creates 2 Merfolk!
  let blueSpellStackId := gNamBlueCast.stack[0]!.objectId
  let gNamCountered := gNamBlueCast.counterStackSpell blueSpellStackId
  let gNamCounteredRes := mustApply (mustApply gNamCountered p0 .pass) p1 .pass
  let namCounteredToks := (gNamCounteredRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Non-blue noncreature spell -> does NOT trigger Namor!
  let gNamRed0 :=
    (insertObject gNamBase redSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gNamRedCast := mustApply (mustApply gNamRed0 p0 (.cast (gNamRed0.player p0).hand.back!)) p0 .pay
  -- Blue creature spell -> does NOT trigger Namor!
  let gNamCrea0 :=
    (insertObject gNamBase blueCrea p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamCreaCast := mustApply (mustApply gNamCrea0 p0 (.cast (gNamCrea0.player p0).hand.back!)) p0 .pay
  let namorOk :=
    gNamBlueCast.stack.size == 2 &&
    namBlueToks.size == 2 &&
    namCounteredToks.size == 2 &&
    gNamRedCast.stack.size == 1 &&
    gNamCreaCast.stack.size == 1

  -- 3. Live `Catalog.occultEpiphany`:
  --    (a) X = 3: draws enchantment/sorcery/instant, discards 2 creatures + 1 land -> creates 2 Spirits (not 3, not 5!).
  --    (b) Ruling 992: X = 2 discarding artifact creature + legendary instant -> creates 3 Spirits (artifact, creature, instant).
  let enchDef : CardDef := { name := "P19 Ench", types := #[.enchantment] }
  let sorcDef : CardDef := { name := "P19 Sorc", types := #[.sorcery] }
  let instDef : CardDef := { name := "P19 Inst", types := #[.instant] }
  let artCreaDef : CardDef := {
    name := "P19 ArtCrea", types := #[.artifact, .creature], subtypes := #[.construct]
    power := some (.fixed 1), toughness := some (.fixed 1)
  }
  let legInstDef : CardDef := {
    name := "P19 LegInst", supertypes := #[.legendary], types := #[.instant]
  }
  let gOcc0 := emptyLibrary g0 p0
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 enchDef p0 (.library p0)) sorcDef p0 (.library p0)) instDef p0 (.library p0)
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 bear p0 (.hand p0)) bear p0 (.hand p0)) plainsDef p0 (.hand p0)
  let gOcc0 := insertObject gOcc0 Catalog.occultEpiphany p0 (.hand p0)
  let occId := (gOcc0.player p0).hand.back!
  let gOcc0 := gOcc0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let gOccCast := mustApply (mustApply (mustApply gOcc0 p0 (.cast occId)) p0 (.chooseX 3)) p0 .pay
  let gOccDisc0 := mustApply (mustApply gOccCast p0 .pass) p1 .pass
  -- Discard the 2 Bears + 1 Plains (2 distinct card types: creature, land) while keeping the 3 drawn spells!
  let occDiscIds := (gOccDisc0.player p0).hand.filter fun id =>
    (gOccDisc0.findObject? id).any (fun o => o.name == "P19 Bear" || o.name == "P19 Plains")
  let gOccDone := Id.run do
    let mut g := gOccDisc0
    for cid in occDiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occSpirits := (gOccDone.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  -- (b) Ruling 992: artifact creature + legendary instant -> 3 distinct card types (artifact, creature, instant)
  let gOcc2_0 := emptyLibrary g0 p0
  let gOcc2_0 := insertObject (insertObject gOcc2_0 plainsDef p0 (.library p0)) plainsDef p0 (.library p0)
  let gOcc2_0 := insertObject (insertObject gOcc2_0 artCreaDef p0 (.hand p0)) legInstDef p0 (.hand p0)
  let gOcc2_0 := insertObject gOcc2_0 Catalog.occultEpiphany p0 (.hand p0)
  let occ2Id := (gOcc2_0.player p0).hand.back!
  let gOcc2_0 := gOcc2_0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }])
  let gOcc2Cast := mustApply (mustApply (mustApply gOcc2_0 p0 (.cast occ2Id)) p0 (.chooseX 2)) p0 .pay
  let gOcc2Disc0 := mustApply (mustApply gOcc2Cast p0 .pass) p1 .pass
  let occ2DiscIds := (gOcc2Disc0.player p0).hand.filter fun id =>
    (gOcc2Disc0.findObject? id).any (fun o => o.name == "P19 ArtCrea" || o.name == "P19 LegInst")
  let gOcc2Done := Id.run do
    let mut g := gOcc2Disc0
    for cid in occ2DiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occ2Spirits := (gOcc2Done.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  let occultEpiphanyOk :=
    occDiscIds.size == 3 &&
    gOccDone.pending == .none &&
    occSpirits.size == 2 &&
    occ2DiscIds.size == 2 &&
    gOcc2Done.pending == .none &&
    occ2Spirits.size == 3

  -- 4. Live `Catalog.ironFistLivingWeapon` & `Catalog.redHulk`: `"any other target"` rejects self-target.
  let gIf0 := addPermanent (addPermanent g0 Catalog.ironFistLivingWeapon p0 p0) bear p1 p1
  let ifId := (gIf0.permanentsOf p0).find? (·.name == Catalog.ironFistLivingWeapon.name) |>.get!.id
  let ifOppBearId := (gIf0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let pumpSpell : CardDef := {
    name := "P19 Pump", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .creature, body := Instruction.pump (.target 0) (.const 1) (.const 1) } }
  }
  let gIf1 :=
    (insertObject gIf0 pumpSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gIfCast := mustApply (mustApply (mustApply gIf1 p0 (.cast (gIf1.player p0).hand.back!)) p0 (.target (.permanent ifId))) p0 .pay
  -- Resolve Iron Fist's cast trigger (grants tap ability until EOT)
  let gIfGranted := mustApply (mustApply gIfCast p0 .pass) p1 .pass
  let ifGrantedAb? := (gIfGranted.activatedAbilitiesOf (gIfGranted.object! ifId))[0]?
  let ifLegalTargets :=
    match ifGrantedAb? with
    | some ab => gIfGranted.legalTargets p0 ab.effect (some ifId)
    | none => #[]
  -- Red Hulk: Enrage puts +1/+1 counter and queues reflexive trigger rejecting Red Hulk itself!
  let gRh0 := addPermanent (addPermanent g0 Catalog.redHulk p0 p0) bear p1 p1
  let rhId := (gRh0.permanentsOf p0).find? (·.name == Catalog.redHulk.name) |>.get!.id
  let rhOppBearId := (gRh0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let gRhDmg := gRh0.withBatch (some testCause) fun g =>
    g.dealDamageFrom "Ping" (g.object! rhId) 1 (cause := some testCause)
  let gRhTrig := gRhDmg.receivePriority p0
  let gRhRefl := mustApply (mustApply gRhTrig p0 .pass) p1 .pass
  let rhReflEntry? := gRhRefl.stack.back?
  let rhLegalTargets :=
    match rhReflEntry?.bind (fun se => gRhRefl.findObject? se.objectId) with
    | some obj => gRhRefl.legalProposedTargets p0 obj
    | none => #[]
  let gRhDone := mustApply (mustApply (mustApply gRhRefl p0 (.target (.player p1))) p0 .pass) p1 .pass
  let selfTargetRejectOk :=
    ifGrantedAb?.isSome &&
    !ifLegalTargets.contains (.permanent ifId) &&
    ifLegalTargets.contains (.permanent ifOppBearId) &&
    ifLegalTargets.contains (.player p1) &&
    !rhLegalTargets.contains (.permanent rhId) &&
    rhLegalTargets.contains (.permanent rhOppBearId) &&
    rhLegalTargets.contains (.player p1) &&
    (gRhDone.player p1).life == (gRh0.player p1).life - 1

  -- 5. Live `Catalog.saltVampire`:
  --    Empty / lands-only opponent hand -> accepting does NOT make opponent draw;
  --    opponent with nonland card -> exiles nonland card AND opponent draws 1.
  let svAb := Catalog.saltVampire.triggeredAbilities[0]!
  let gSvLand0 := insertObject (addPermanent g0 Catalog.saltVampire p0 p0) plainsDef p1 (.hand p1)
  let svId1 := (gSvLand0.permanentsOf p0).find? (·.name == Catalog.saltVampire.name) |>.get!.id
  let gSvLand1 := gSvLand0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvLandDone :=
    match gSvLand1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvLand1 q .accept
    | _ => gSvLand1
  let gSvNonland0 := insertObject gSvLand0 boltDef p1 (.hand p1)
  let svBoltId := (gSvNonland0.player p1).hand.find? (fun id => (gSvNonland0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let gSvNl1 := gSvNonland0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvNl2 :=
    match gSvNl1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvNl1 q .accept
    | _ => gSvNl1
  let gSvNlDone :=
    match gSvNl2.pending with
    | .resolutionChoice q (.chooseObjects ..) => mustApply gSvNl2 q (.choosePermanents #[svBoltId])
    | _ => gSvNl2
  let saltVampireOk :=
    gSvLandDone.pending == .none &&
    (gSvLandDone.player p1).hand.size == 1 &&
    gSvNlDone.pending == .none &&
    (gSvNlDone.followMovedToZone? svBoltId (· == .exile)).isSome &&
    (gSvNlDone.player p1).hand.size == 2

  -- 6. Live Plan enchantment (`Catalog.doomReignsSupreme`) CR 608.2c order:
  --    life loss and life gain RulesEvents precede the `.put .plan` counter RulesEvent.
  let gPlan0 := addPermanent g0 Catalog.doomReignsSupreme p0 p0
  let planId := (gPlan0.permanentsOf p0).find? (·.name == Catalog.doomReignsSupreme.name) |>.get!.id
  let planAb := Catalog.doomReignsSupreme.triggeredAbilities[0]!
  let prePlanEvs := gPlan0.events.size
  let gPlanRes := gPlan0.applyTriggeredAbility p0 planAb (some planId) #[]
  let planSlice := gPlanRes.events.extract prePlanEvs gPlanRes.events.size
  let loseIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let gainIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.gained ..)) => true | _ => false
  let planCtrIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.permanent (.counters _ .plan (.put 1) _)) => true | _ => false
  let planOrderOk :=
    match loseIdx?, gainIdx?, planCtrIdx? with
    | some li, some gi, some pi =>
      li < pi && gi < pi &&
      (gPlanRes.object! planId).status.counterCount .plan == 1 &&
      (gPlanRes.player p1).life == (gPlan0.player p1).life - 1 &&
      (gPlanRes.player p0).life == (gPlan0.player p0).life + 1
    | _, _, _ => false

  mustHold "p19_cloakAndDagger" cloakAndDaggerOk &&
  mustHold "p19_namor" namorOk &&
  mustHold "p19_occultEpiphany" occultEpiphanyOk &&
  mustHold "p19_selfTargetReject" selfTargetRejectOk &&
  mustHold "p19_saltVampire" saltVampireOk &&
  mustHold "p19_planOrder" planOrderOk &&
  mustHold "p19.replay" (replayOk #[
    gCdRetHand, gCdRetCrea, gCdDecline, gCdLeftRes, gCdCtrlDone, gCdHexDone,
    gNamBlueRes, gNamCounteredRes, gOccDone, gOcc2Done,
    gIfGranted, gRhDone, gSvLandDone, gSvNlDone, gPlanRes
  ])

end Phase19Regressions

end Mtg.Engine.EventTests
