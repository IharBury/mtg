import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 17 Event Alignment Isolation Tests (CR 500.4–5 / 514.3 / 603.3c–d / 603.4 / 608.2a–c / 608.3b–c,f / 610.3 / 611.2a / 704.3 / 704.5d–e,j / 707.10 / 707.12 / 734.1 / 800.4)

1. Nested-batch `currentBatch` replay & shared `EffectId` fidelity across `Pending.chooseReplacement`.
2. CR 734.1 `reverseToProposalCheckpoint?` filtering of `.waitingTriggers` and `DelayedTriggerEvent.consumed`.
3. Pause-safe continuations (`putShadowCounter`, `applyPut` `.asArtifact`, `untapUnblockable`, `finishPlaceSearched`, `factOrFictionGyLoop`, `castFreeCopy`, `pass`/`concede` `consecutivePasses` & `pendingPriority`) and `0`-counter log parity.
4. CR 603.3c–d modal trigger stack announcement (`chooseUpToXModes`, `stackHydeMode`, `oneUnused` / `oneUnusedThisTurn`), mandatory target removal (`putQueuedTrigger`), CR 707.10 stack-copy mode preservation, and CR 113.7a LKI resolution.
5. CR 603.4 / 608.2a intervening-`"if"` & trigger checks (`gingerbrute`, `obAngel`, `tamiyoStun`, `windcragSiege`, `copySelfNonlegendary`).
6. CR 704.5d–e / 707.10 / 707.12 card & permanent spell copy lifecycle (`.uldarosCopies`), CR 608.2b / 608.3b–c / 303.4a,c Aura resolution (`secretInvasion`, hexproof fizzle, copy cease), and multi-target retargeting validation.
7. CR 704.3 / 704.5j recursive `keepLegend` `preBf`, CR 610.3 post-departure `linkedExile` separate batch, CR 303.4f two-pass simultaneous entry Aura `preBattlefield` check (`placeSearchedBatch` & `returnLinkedExileLoop`), and *Worlds Within Worlds* separate sequential CR 608.2c batches.
8. CR 800.4 `mayThen` departure decline & pregame concessions (`declareMulligan` & `.mayBeginOnBattlefield`), silent cleanup `finishPostSbaCleanup` routing through `beginTurn`, and step/phase `EffectDuration` expiry (`CR 500.4–5 / 511.2 / 611.2a`). -/
section Phase17EventAlignment

private def samsonDef17 : CardDef :=
  { bear with name := "Phase17 Doc Samson", staticAbilities := #[.extraCounterOnPermanents] }

private def misterHydeDef17 : CardDef :=
  creature "Mister Hyde, Monster Within" { symbols := #[.generic 2, .colored .green] } #[.human, .villain] 2 2
    (supertypes := #[.legendary])
    (oracleText := "At the beginning of your upkeep, choose one —\n• Put a +1/+1 counter on Mister Hyde.\n• Remove a counter from a creature you control. If you do, draw a card.")

private def wreckingCrewDef17 : CardDef :=
  creature "The Ruinous Wrecking Crew" { symbols := #[.x, .colored .black, .colored .red] } #[.human, .villain] 2 2
    (supertypes := #[.legendary])
    (oracleText := "The Ruinous Wrecking Crew enters with X +1/+1 counters on it.\nWhen The Ruinous Wrecking Crew enters, choose up to X —\n• Discard a card, then draw a card.\n• Target opponent loses 2 life.\n• Destroy target token.\n• Each player sacrifices a creature of their choice.")

private def windcragDef17 : CardDef :=
  enchantment "Windcrag Siege" ManaCost.empty
    "As this enchantment enters, choose Mardu or Jeskai.\n• Mardu — If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.\n• Jeskai — At the beginning of your upkeep, create a 1/1 red Goblin creature token. It gains lifelink and haste until end of turn."

private def secretInvasionDef17 : CardDef :=
  aura "Secret Invasion" ManaCost.empty "Enchant creature you control"

private def worldsDef17 : CardDef :=
  sorcery "Worlds Within Worlds" ManaCost.empty
    "Exile all creatures. Each player may put any number of creature cards from their hand onto the battlefield. Then put all cards exiled this way into their owners' hands. Exile Worlds Within Worlds."

-- 1. Nested-batch `currentBatch` replay & shared `EffectId` fidelity across `Pending.chooseReplacement`.
#guard
  let gN0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) samsonDef17 me me
  let bId := (gN0.battlefield.filter (·.name == bear.name))[0]!.id
  let docId := (gN0.battlefield.filter (·.name == "Phase17 Doc Samson"))[0]!.id
  let idDocPlus : ReplacementId := { kind := .extraCounterOnPermanents, object := some docId, counterKind := some .plusOnePlusOne }
  let idCntDbl : ReplacementId := { kind := .multiplyCountersPut, object := some bId }
  let gN0 : Game := gN0.createEffect
    (.replacement { id := idCntDbl, source := some bId, controller := some me, affectedPlayer := me,
                    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let gOuterPaused : Game :=
    gN0.withBatch none fun g =>
      g.addPlusOnePlusOneTo (g.object! bId) 1 (cause := some testCause)
  let outerOk : Bool :=
    match gOuterPaused.currentBatch, gOuterPaused.pending with
    | some (_, none), .chooseReplacement p cs => p == me && cs.size == 2
    | _, _ => false
  let nextEffBefore := gN0.nextEffectId
  let gNestedPaused : Game :=
    gN0.withBatch none fun g =>
      g.withBatch (some (.oneShotEffect none (some docId) (some me))) fun g =>
        let g := g.pumpPermanent (g.object! bId) 2 2
        g.addPlusOnePlusOneTo (g.object! bId) 1
  let mintedEffId : EffectId := ⟨nextEffBefore⟩
  let innerBatchOk : Bool :=
    (match gNestedPaused.currentBatch with
     | some (_, some (.oneShotEffect (some eid) (some s) (some c))) =>
       eid == mintedEffId && s == docId && c == me
     | _ => false) &&
    gNestedPaused.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.continuousEffect (.created _ _)), some (.oneShotEffect (some eid) (some s) (some c)) =>
        eid == mintedEffId && s == docId && c == me
      | _, _ => false)
  let gNestedResumed : Game := mustApply gNestedPaused me (.chooseReplacement idDocPlus)
  let resumedOk : Bool :=
    gNestedResumed.pending == .none &&
    gNestedResumed.currentBatch.isNone &&
    (gNestedResumed.object! bId).status.plusOnePlusOne == 4

  mustHold "1.outerOk" outerOk &&
  mustHold "1.innerBatchOk" innerBatchOk &&
  mustHold "1.resumedOk" resumedOk &&
  mustHold "1.replay" ([gOuterPaused, gNestedPaused, gNestedResumed].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. CR 734.1 `reverseToProposalCheckpoint?` filtering of `.waitingTriggers` & `DelayedTriggerEvent.consumed`.
#guard
  let deathWatcherAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .creatureYouControlDies
      { body := Instruction.gainLifeFixed 2 }
  let watcherDef : CardDef :=
    { bear with name := "Phase17 Watcher", triggeredAbilities := #[deathWatcherAb] }
  let gR0 : Game := addPermanent (addPermanent miniAfterDraw watcherDef me me) hero me me
  let heroId := (gR0.battlefield.filter (·.name == hero.name))[0]!.id
  let dtSpec : DelayedTrigger := {
    controller := me
    kind := .copyNextInstantSorceryThisTurn
    cause := testCause
  }
  let gR0 : Game := gR0.record (GameEvent.delayedTriggerCreated gR0.turnNumber dtSpec)
  let gCkpt : Game := gR0.pushProposalScope me (.spell true)
  let gAct0 : Game :=
    gCkpt.withProposalAction .costAction fun g =>
      let g := g.moveToOwnerGraveyard (g.object! heroId) "dies" (verb := some .sacrifice) (cause := some testCause)
      let g := g.change (.waitingTriggers g.waitingTriggers)
      g.record (GameEvent.delayedTriggerConsumed g.turnNumber dtSpec)
  let topLib := (gAct0.player me).library.back!
  let gAct1 : Game :=
    gAct0.withProposalAction .manaAbility fun g =>
      let g := g.record (GameEvent.revealed g.turnNumber me #[topLib] (cause := some (.gameRule .spellCast)))
      g.addMana me (.colored .red) (cause := some (.gameRule .spellCast))
  let preRevHasTrigAndConsumed : Bool :=
    gAct1.waitingTriggers.size == 1 && gAct1.delayedTriggers.isEmpty
  let gRev : Game :=
    match gAct1.reverseToProposalCheckpoint? with
    | .ok g => g
    | .error e => panic! e
  let revFilteredOk : Bool :=
    preRevHasTrigAndConsumed &&
    (gRev.findObject? heroId).any (·.isOnBattlefield) &&
    (gRev.player me).manaPool.red == 1 &&
    gRev.waitingTriggers.isEmpty &&
    gRev.delayedTriggers.contains dtSpec

  mustHold "2.revFilteredOk" revFilteredOk &&
  mustHold "2.replay" ([gAct1, gRev].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. Pause-safe continuations & `0`-counter log parity.
namespace Part3G13

-- 3a. `putShadowCounter` across `Pending.chooseReplacement` and `0`-counter replacement guard.
private def gSh0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) samsonDef17 me me

private def shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id

private def docSh := (gSh0.battlefield.filter (·.name == "Phase17 Doc Samson"))[0]!.id

private def idDocSh : ReplacementId := { kind := .extraCounterOnPermanents, object := some docSh, counterKind := some .shadow }

private def idDblSh : ReplacementId := { kind := .multiplyCountersPut, object := some shBear }

private def gSh1 : Game := gSh0.createEffect
  (.replacement { id := idDblSh, source := some shBear, controller := some me, affectedPlayer := me,
                  kind := .modifyCountersPut (some shBear) (some .shadow) 0 2 }) (cause := some testCause)

private def gShPaused : Game := gSh1.putShadowCounter (gSh1.object! shBear)

private def gShDone : Game := mustApply gShPaused me (.chooseReplacement idDocSh)

-- `0`-counter replacement guard for both `putShadowCounter` and `addPlusOnePlusOneTo`:
private def gZero0 : Game := addPermanent miniAfterDraw bear me me

private def zBear := (gZero0.battlefield.filter (·.name == bear.name))[0]!.id

private def idZero : ReplacementId := { kind := .multiplyCountersPut, object := some zBear }

private def gZero1 : Game := gZero0.createEffect
  (.replacement { id := idZero, source := some zBear, controller := some me, affectedPlayer := me,
                  kind := .modifyCountersPut (some zBear) none 0 0 }) (cause := some testCause)

private def gZero2 : Game := (gZero1.putShadowCounter (gZero1.object! zBear)).addPlusOnePlusOneTo (gZero1.object! zBear) 2 (cause := some testCause)

-- 3b. `applyPut` (`.source, .asArtifact, .none`) across `Pending.chooseReplacement` & exile redirect.
private def oddHeroDef : CardDef := { hero with name := "Phase17 Odd Hero", staticAbilities := #[.asEntersChooseOddEven] }

private def gArt0 : Game := insertObject miniAfterDraw oddHeroDef me (.graveyard me)

private def gyHero := (gArt0.player me).graveyard.back!

private def gArtPaused : Game := gArt0.applyTriggeredAbility me
  (TriggeredAbility.mkTrigger .thisDies {
    body := .moveZone .this (.battlefield .owner) .put { enterTypeMod? := some { mode := .set, types := #[.artifact] } }
  }) (some gyHero)

private def gArtDone : Game := mustApply gArtPaused me (.chooseMode 0)

-- 3c. `applyFra` `.untapUnblockable` across stun-counter `Pending.chooseReplacement`.
private def gUU0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero me me

private def uuBear := (gUU0.battlefield.filter (·.name == bear.name))[0]!.id

private def uuHero := (gUU0.battlefield.filter (·.name == hero.name))[0]!.id

private def idStunSelf : ReplacementId := { kind := .stunCounterUntap, object := some uuBear }

private def idStunExt : ReplacementId := { kind := .stunCounterUntap, object := some uuHero }

private def gUU1 : Game :=
  ((gUU0.becomeTapped (gUU0.object! uuBear) (cause := some testCause)).recordPutCounters
    uuBear .stun 1 (some me) (cause := some testCause)).createEffect
    (.replacement { id := idStunExt, source := some uuHero, controller := some me, affectedPlayer := me,
                    kind := .stunCounterUntap uuBear }) (cause := some testCause)

private def uuEff : Effect := {
  targets := .creature
  body := .seq #[
    Instruction.untap (.target 0),
    Instruction.cantBeBlocked (.target 0)
  ]
}

private def gUUPaused : Game := gUU1.applyEffect me uuEff #[Target.permanent uuBear] (sourceId := some uuHero)

private def gUUDone : Game := mustApply gUUPaused me (.chooseReplacement idStunSelf)

#guard
  let logBeforeSh := gSh1.log.size
  let shPausedOk : Bool :=
    (match gShPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    !(gShPaused.currentSubtypes (gShPaused.object! shBear)).contains .wraith &&
    !(gShPaused.log.extract logBeforeSh gShPaused.log.size).any (·.contains "shadow counter")
  let shDoneOk : Bool :=
    gShDone.pending == .none &&
    (gShDone.object! shBear).status.counterCount .shadow == 4 &&
    (gShDone.currentSubtypes (gShDone.object! shBear)).contains .wraith &&
    (gShDone.log.extract logBeforeSh gShDone.log.size).any (·.contains "gets a shadow counter")
  let logBeforeZ := gZero1.log.size
  let zeroCounterGuardOk : Bool :=
    (gZero2.object! zBear).status.plusOnePlusOne == 0 &&
    (gZero2.object! zBear).status.counterCount .shadow == 0 &&
    !(gZero2.currentSubtypes (gZero2.object! zBear)).contains .wraith &&
    gZero2.log.size == logBeforeZ
  let logBeforeArt := gArt0.log.size
  let artPausedOk : Bool :=
    (match gArtPaused.pending with | .chooseReplacement p _ => p == me | _ => false) &&
    !(gArtPaused.log.extract logBeforeArt gArtPaused.log.size).any (·.contains "returns as an artifact")
  let enteredHero := (gArtDone.battlefield.filter (·.name == "Phase17 Odd Hero"))[0]!
  let artDoneOk : Bool :=
    gArtDone.pending == .none &&
    (gArtDone.types enteredHero).contains .artifact &&
    (gArtDone.log.extract logBeforeArt gArtDone.log.size).any (·.contains "returns as an artifact")
  let uuPausedOk : Bool :=
    (match gUUPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    !gUUPaused.hasCantBeBlocked (gUUPaused.object! uuBear)
  let uuDoneOk : Bool :=
    gUUDone.pending == .none &&
    (gUUDone.object! uuBear).status.tapped &&
    (gUUDone.object! uuBear).status.stun == 0 &&
    gUUDone.hasCantBeBlocked (gUUDone.object! uuBear)
  mustHold "3a.shPausedOk" shPausedOk &&
  mustHold "3a.shDoneOk" shDoneOk &&
  mustHold "3a.zeroCounterGuardOk" zeroCounterGuardOk &&
  mustHold "3b.artPausedOk" artPausedOk &&
  mustHold "3b.artDoneOk" artDoneOk &&
  mustHold "3c.uuPausedOk" uuPausedOk &&
  mustHold "3c.uuDoneOk" uuDoneOk

#guard
  -- 3d. `moveCardsToGraveyardLoop` across competing graveyard-exile replacements.
  let gFoF0 : Game := insertObject (insertObject miniAfterDraw bear me (.library me)) hero me (.library me)
  let libFoF := (gFoF0.player me).library
  let fofC1 := libFoF.back!
  let fofC2 := libFoF[libFoF.size - 2]!
  let idExA : ReplacementId := { kind := .finalityCounterExile, object := some fofC1 }
  let idExB : ReplacementId := { kind := .exileOppDeath, object := some fofC1 }
  let gFoF1 : Game := (gFoF0.createEffect
    (.replacement { id := idExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some fofC1) false })
    (cause := some testCause)).createEffect
    (.replacement { id := idExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some fofC1) false })
    (cause := some testCause)
  let gFoFPaused : Game := gFoF1.moveCardsToGraveyardLoop #[fofC1, fofC2]
  let fofPausedOk : Bool :=
    (match gFoFPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gFoFPaused.object! fofC2).zone == .library me
  let gFoFDone : Game := mustApply gFoFPaused me (.chooseReplacement idExA)
  let fofDoneOk : Bool :=
    gFoFDone.pending == .none &&
    (gFoFDone.followMovedToZone? fofC1 (· == .exile)).isSome &&
    (gFoFDone.followMovedToZone? fofC2 (· == .graveyard me)).isSome
  -- 3e. `PriorityActions.pass` resets `consecutivePasses` before `resolveTop`.
  let instDrawDef : CardDef := {
    name := "Phase17 Quick Draw"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := Effect.draw 1 }
  }
  let gPass0 : Game := insertObject miniAfterDraw instDrawDef me (.hand me)
  let qdId := (gPass0.player me).hand.back!
  let gPass1 : Game := mustApply gPass0 me (.cast qdId)
  let gPass2 : Game := mustApply (mustApply gPass1 me .pass) opp .pass
  let passResetOk : Bool := gPass2.consecutivePasses == 0 && gPass2.stack.isEmpty
  mustHold "3d.fofPausedOk" fofPausedOk &&
  mustHold "3d.fofDoneOk" fofDoneOk &&
  mustHold "3e.passResetOk" passResetOk &&
  mustHold "3.replay" ([gShPaused, gShDone, gZero2, gArtPaused, gArtDone, gUUPaused, gUUDone, gFoFPaused, gFoFDone, gPass2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G13

-- 4. CR 603.3c–d modal trigger stack announcement, mandatory target removal, stack-copy mode preservation, & LKI resolution.
#guard
  -- 4a. Mandatory-target non-FRA triggered ability with zero legal targets is removed in `putQueuedTrigger` (CR 603.3d).
  let mandTargetAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := .oppCreature, body := Instruction.destroy (.target 0) }
  let mandWatcherDef : CardDef := { bear with name := "Phase17 Mandatory Watcher", triggeredAbilities := #[mandTargetAb] }
  let gMand0 : Game := addPermanent miniAfterDraw mandWatcherDef me me
  let logBeforeMand := gMand0.log.size
  let gMand1 : Game := (gMand0.gainLife me 1 (cause := some testCause)).receivePriority me
  let mandRemovedOk : Bool :=
    gMand1.stack.isEmpty &&
    gMand1.waitingTriggers.isEmpty &&
    (gMand1.log.extract logBeforeMand gMand1.log.size).any (·.contains "no legal target")

  -- 4b. `.oneUnused` (`gollumMode`): announces mode on stack placement, copies preserve announced mode (CR 707.10),
  --     resolves using LKI even after source left `.battlefield` (CR 113.7a), and once all 3 modes are chosen,
  --     a 4th placement removes the ability with `noLegalMode` and WITHOUT `StackObjectEvent.resolved`!
  let gollumTrigAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode
  let gollumTestDef : CardDef := { bear with name := "Phase17 Gollum Test", triggeredAbilities := #[gollumTrigAb] }
  let gGol0 : Game := addPermanent miniAfterDraw gollumTestDef me me
  let golId := (gGol0.battlefield.filter (·.name == "Phase17 Gollum Test"))[0]!.id
  -- Trigger 1: choose mode 2 (draw a card), copy stack ability, destroy source before resolving, then resolve both!
  let gGolStack0 : Game := gGol0.putTriggeredAbilityOnStack me (gGol0.object! golId) gollumTrigAb "triggers" (eventCause := some testCause)
  let golPromptedOnStack : Bool :=
    match gGolStack0.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTriggerUnused _ (some sid) true) avail _)) =>
      p == me && sid == golId && avail == #[0, 1, 2]
    | _ => false
  let gGolChosen0 : Game := mustApply gGolStack0 me (.chooseMode 2)
  let stackAbId := gGolChosen0.stack.back!.objectId
  let announcedOnStackOk : Bool := gGolChosen0.chosenModesOf (gGolChosen0.object! stackAbId) == #[2]
  let gGolCopied : Game := (gGolChosen0.copyStackSpellWithId (gGolChosen0.object! stackAbId) me).1
  let copyAbId := gGolCopied.stack.back!.objectId
  let copyPreservedModeOk : Bool := gGolCopied.chosenModesOf (gGolCopied.object! copyAbId) == #[2]
  -- Destroy `golId` before resolving either the copy or the original ability (CR 113.7a LKI):
  let gGolSrcDead : Game := gGolCopied.moveToOwnerGraveyard (gGolCopied.object! golId) "dies" (verb := some .destroy) (cause := some testCause)
  let handBeforeGol := (gGolSrcDead.player me).hand.size
  let gGolResBoth : Game := gGolSrcDead.resolveTop.resolveTop
  let golLkiAndCopyResOk : Bool := (gGolResBoth.player me).hand.size == handBeforeGol + 2

  -- Re-add a fresh source, choose modes 0, 1, and 2 across 3 placements, then verify a 4th placement is removed via `noLegalMode` without `resolved`:
  let gEx0 : Game := addPermanent miniAfterDraw gollumTestDef me me
  let exSrc := (gEx0.battlefield.filter (·.name == "Phase17 Gollum Test"))[0]!.id
  let placeAndChoose (g : Game) (m : Nat) : Game :=
    let g1 := g.putTriggeredAbilityOnStack me (g.object! exSrc) gollumTrigAb "triggers" (eventCause := some testCause)
    (mustApply g1 me (.chooseMode m)).resolveTop
  let gEx3 : Game := placeAndChoose (placeAndChoose (placeAndChoose gEx0 0) 1) 2
  let preFourthIdx := gEx3.events.size
  let gEx4 : Game := gEx3.putTriggeredAbilityOnStack me (gEx3.object! exSrc) gollumTrigAb "triggers" (eventCause := some testCause)
  let fourthSlice := gEx4.events.extract preFourthIdx gEx4.events.size
  let fourthNoLegalModeOk : Bool :=
    gEx4.stack.isEmpty &&
    fourthSlice.any (fun e => e.cause? == some (.gameRule .noLegalMode)) &&
    !fourthSlice.any (fun e => match e.change with | .rules (.stackObject (.resolved ..)) => true | _ => false)

  -- 4c. *Mister Hyde* and *The Ruinous Wrecking Crew* (generic `.stackTrigger`):
  let gHyde0 : Game := addPermanent miniAfterDraw misterHydeDef17 me me
  let hydeId := (gHyde0.battlefield.filter (·.name == misterHydeDef17.name))[0]!.id
  let hydeAb := misterHydeDef17.triggeredAbilities[0]!
  let gHydeStack : Game := gHyde0.putTriggeredAbilityOnStack me (gHyde0.object! hydeId) hydeAb "combat" (eventCause := some testCause)
  let hydePromptOk : Bool :=
    match gHydeStack.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger objId 1 1 #[]) ..)) =>
      p == me && objId == gHydeStack.stack.back!.objectId
    | _ => false
  let gHydeMode0 : Game := (mustApply gHydeStack me (.chooseMode 0)).resolveTop
  let hydeResolvedOk : Bool := (gHydeMode0.object! hydeId).status.plusOnePlusOne == 1

  let gCrew0 : Game := insertObject miniAfterDraw wreckingCrewDef17 me (.hand me)
  let crewHandId := (gCrew0.player me).hand.back!
  let gCrewMana : Game := ((gCrew0.addMana me (.colored .black) 2 (cause := some testCause)).addMana
    me (.colored .red) 2 (cause := some testCause))
  let gCrewCast : Game := mustApply (mustApply (mustApply gCrewMana me (.cast crewHandId)) me (.chooseX 2)) me .pay
  let gCrewEntered : Game := gCrewCast.resolveTop.receivePriority me
  let crewPromptOnStackOk : Bool :=
    match gCrewEntered.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => p == me
    | _ => false
  let oppLifeBefore := (gCrewEntered.player opp).life
  -- Mode 1 is `"Target opponent loses 2 life"`, then decline 2nd mode (`choose up to X`) and target `opp`:
  let gCrewMode1 : Game := mustApply (mustApply (mustApply gCrewEntered me (.chooseMode 1)) me .decline) me (.target (.player opp))
  let gCrewResolved : Game := gCrewMode1.resolveTop
  let crewResolvedOk : Bool := (gCrewResolved.player opp).life == oppLifeBefore - 2

  mustHold "4a.mandRemovedOk" mandRemovedOk &&
  mustHold "4b.golPromptedOnStack" golPromptedOnStack &&
  mustHold "4b.announcedOnStackOk" announcedOnStackOk &&
  mustHold "4b.copyPreservedModeOk" copyPreservedModeOk &&
  mustHold "4b.golLkiAndCopyResOk" golLkiAndCopyResOk &&
  mustHold "4b.fourthNoLegalModeOk" fourthNoLegalModeOk &&
  mustHold "4c.hydePromptOk" hydePromptOk &&
  mustHold "4c.hydeResolvedOk" hydeResolvedOk &&
  mustHold "4c.crewPromptOnStackOk" crewPromptOnStackOk &&
  mustHold "4c.crewResolvedOk" crewResolvedOk &&
  mustHold "4.replay" ([gMand1, gGolChosen0, gGolCopied, gGolResBoth, gEx4, gHydeMode0, gCrewEntered, gCrewResolved].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. CR 603.4 / 608.2a intervening-`"if"` & trigger checks (`gingerbrute`, `obAngel`, `tamiyoStun`, `windcragSiege`, `copySelfNonlegendary`).
namespace Part3G15

-- 5a. Gingerbrute monarch trigger: requires `isMonarch` on both trigger and resolution.
private def gingerAb : TriggeredAbility := TriggeredAbility.ofPattern .stepYourUpkeep
  (Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1))
  (interveningIf? := some TriggeredAbility.condYouAreMonarch)

private def gingerSrcDef : CardDef := { bear with name := "Phase17 Ginger Court", triggeredAbilities := #[gingerAb] }

private def gGin0 : Game := addPermanent miniAfterDraw gingerSrcDef me me

private def gGinMonarch0 : Game := gGin0.becomeMonarch me

private def gGinTrig : Game := (gGinMonarch0.record (GameEvent.stepped gGinMonarch0.turnNumber .upkeep me)).receivePriority me

private def gGinLostMonarch : Game := (gGinTrig.becomeMonarch opp).resolveTop

private def gGinKeptMonarch : Game := gGinTrig.resolveTop

-- 5b. Ob Nixilis Angel trigger: requires `loggedLifeGained > 0` on trigger and resolution.
private def obAb : TriggeredAbility := TriggeredAbility.ofPattern .stepEachEndStep
  (Instruction.ifThen (TriggeredAbility.condGainedLifeAtLeast 1) (Instruction.createTokensFixed .angel44white 1))
  (interveningIf? := some (TriggeredAbility.condGainedLifeAtLeast 1))

private def obSrcDef : CardDef := { bear with name := "Phase17 Angelic Watcher", triggeredAbilities := #[obAb] }

private def gOb0 : Game := addPermanent miniAfterDraw obSrcDef me me

private def gObLife : Game := (gOb0.gainLife me 1 (cause := some testCause)).record (GameEvent.stepped gOb0.turnNumber .end me)

-- 5c. Tamiyo stun trigger: triggers ONLY if `me` is monarch at combat damage, does NOT recheck `isMonarch` at resolution,
--     and taps + stuns ALL creatures that dealt combat damage to `me` in that batch!
private def tamAb : TriggeredAbility := TriggeredAbility.ofPattern
  (.whenCond .combatDamageToYou TriggeredAbility.condYouAreMonarch)
  (Instruction.tapAndStun .triggerSubject) (grouping := .oncePerBatch)

private def tamSrcDef : CardDef := { bear with name := "Phase17 Tamiyo Watcher", triggeredAbilities := #[tamAb] }

private def gTam0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw tamSrcDef me me) bear opp opp) hero opp opp

private def oppBear := (gTam0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp))[0]!.id

private def oppHero := (gTam0.battlefield.filter (fun o => o.name == hero.name && o.controller == some opp))[0]!.id

private def combatCause : EventCause := .turnBased (.dealCombatDamage false)

private def dealCombatBatch (g : Game) : Game :=
  g.withBatch (some combatCause) fun (g : Game) =>
    let g : Game := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! oppBear)) me 2 true (cause := combatCause))
    g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! oppHero)) me 2 true (cause := combatCause))

private def gTamMonarch0 : Game := (dealCombatBatch (gTam0.becomeMonarch me)).receivePriority me

private def gTamMonarch : Game := mustApply gTamMonarch0 me (.stackTriggers #[0, 1, 2])

-- Top two of stack are the inherent per-creature monarch triggers (`opp` steals the monarchy); `tamiyoStun` STILL resolves next and stuns BOTH `oppBear` and `oppHero`!
private def gTamRes1 : Game := gTamMonarch.resolveTop.resolveTop

private def gTamRes : Game := gTamRes1.resolveTop

-- 5d. *Windcrag Siege* (`windcragDef17`): `"Mardu"` does not trigger upkeep Goblin; `"Jeskai"` does!
private def putSiegeWithMode (modeIdx : Nat) : Game :=
  let g0 := insertObject miniAfterDraw windcragDef17 me (.hand me)
  let cid := (g0.player me).hand.back!
  let (g1, _) := g0.putOntoBattlefield cid me (cause := some testCause)
  mustApply g1 me (.chooseMode modeIdx)

private def gMardu : Game := putSiegeWithMode 0

private def gMarduUpkeep : Game := gMardu.record (GameEvent.stepped gMardu.turnNumber .upkeep me)

private def gJeskai : Game := putSiegeWithMode 1

private def gJeskaiUpkeep : Game := ((gJeskai.record (GameEvent.stepped gJeskai.turnNumber .upkeep me)).receivePriority me).resolveTop

#guard
  let gGinNoMonarch : Game := gGin0.record (GameEvent.stepped gGin0.turnNumber .upkeep me)
  let gingerOk : Bool :=
    gGinNoMonarch.waitingTriggers.isEmpty &&
    gGinTrig.stack.size == 1 &&
    !(gGinLostMonarch.permanentsOf me).any (·.name == "Gingerbrute") &&
    gGinLostMonarch.events.any (fun e => match e.change with | .rules (.stackObject (.removedOnResolution ..)) => true | _ => false) &&
    (gGinKeptMonarch.permanentsOf me).any (·.name == "Gingerbrute")
  let gObNoLife : Game := gOb0.record (GameEvent.stepped gOb0.turnNumber .end me)
  let obOk : Bool := gObNoLife.waitingTriggers.isEmpty && gObLife.waitingTriggers.size == 1
  let gTamNoMonarch : Game := dealCombatBatch gTam0
  let tamiyoOk : Bool :=
    gTamNoMonarch.waitingTriggers.isEmpty &&
    gTamMonarch.stack.size == 3 &&
    (gTamRes1.player opp).isMonarch &&
    (gTamRes.object! oppBear).status.tapped && (gTamRes.object! oppBear).status.stun == 1 &&
    (gTamRes.object! oppHero).status.tapped && (gTamRes.object! oppHero).status.stun == 1
  let windcragOk : Bool :=
    gMarduUpkeep.waitingTriggers.isEmpty &&
    (gJeskaiUpkeep.permanentsOf me).any (fun o => o.printed.isToken && gJeskaiUpkeep.hasSubtype o .goblin)
  mustHold "5a.gingerOk" gingerOk &&
  mustHold "5b.obOk" obOk &&
  mustHold "5c.tamiyoOk" tamiyoOk &&
  mustHold "5d.windcragOk" windcragOk

#guard
  -- 5e. `copySelfNonlegendary`: nontoken triggers & resolves via LKI even if source left `.battlefield`, while token copy does NOT trigger!
  let selfCopyAb : TriggeredAbility := TriggeredAbility.onEnterIfNotTokenCopySelf
  let selfCopyDef : CardDef := { bear with name := "Phase17 Clone Legend", supertypes := #[.legendary], triggeredAbilities := #[selfCopyAb] }
  let gSC0 : Game := insertObject miniAfterDraw selfCopyDef me (.hand me)
  let scHandId := (gSC0.player me).hand.back!
  let (gSC1, scPermId) := gSC0.putOntoBattlefield scHandId me (cause := some testCause)
  let gSC1 := gSC1.afterPermanentEnters (gSC1.object! scPermId) |>.receivePriority me
  -- Destroy `scPermId` before its ETB resolves -> LKI still creates two nonlegendary token copies, and neither token copy re-triggers `selfCopyAb`!
  let gSC2 : Game := (gSC1.moveToOwnerGraveyard (gSC1.object! scPermId) "dies" (verb := some .destroy) (cause := some testCause)).resolveTop
  let tokenClones := (gSC2.permanentsOf me).filter (fun o => o.name == "Phase17 Clone Legend" && o.printed.isToken)
  let selfCopyOk : Bool :=
    tokenClones.size == 2 &&
    tokenClones.all (fun o => !(gSC2.supertypes o).contains .legendary) &&
    gSC2.waitingTriggers.isEmpty
  mustHold "5e.selfCopyOk" selfCopyOk &&
  mustHold "5.replay" ([gGinLostMonarch, gGinKeptMonarch, gObLife, gTamRes, gMarduUpkeep, gJeskaiUpkeep, gSC2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G15

-- 6. CR 704.5d–e / 707.10 / 707.12 card & permanent spell copy lifecycle, CR 608.2b / 608.3b–c / 303.4a,c Aura resolution, & retargeting.
namespace Part3G16

-- 6a. `.uldarosCopies`: exiled card copies have `isToken == false && isCopy == true`, survive `checkSBA` in `.exile` and `.stack`,
--     permanent card copies resolve onto `.battlefield` with `isToken == true` (CR 608.3f / 707.10f), instant/sorcery copies
--     cease to exist on resolution, and declining remaining exiled copies sweeps them via CR 704.5e `copiesOutside`!
private def freeInstDef : CardDef := {
  name := "Phase17 Free Bolt"
  manaCost := ManaCost.ofGeneric 1
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 3 }
}

private def gUl0 : Game := insertObject (insertObject miniAfterDraw bear me (.graveyard me)) freeInstDef me (.graveyard me)

private def gyBear := ((gUl0.player me).graveyard.filter (fun id => (gUl0.object! id).name == bear.name))[0]!

private def gyInst := ((gUl0.player me).graveyard.filter (fun id => (gUl0.object! id).name == "Phase17 Free Bolt"))[0]!

private def uldEff : Effect := { uldarosTheorix.triggeredAbilities[0]!.effect with targets := .none }

private def gUl1 : Game := gUl0.applyAbilityEffect me uldEff #[Target.card gyBear, Target.card gyInst]

private def exCopies := gUl1.objects.filter (fun o => o.zone == .exile && o.isCopy)

private def bearCopyExId := (exCopies.filter (·.name == bear.name))[0]!.id

private def instCopyExId := (exCopies.filter (·.name == "Phase17 Free Bolt"))[0]!.id

-- Cast the permanent card copy (`bearCopyExId`), decline the exiled instant copy, and also verify `checkSBA` sweeps
-- non-token `isCopy` objects outside `.stack`/`.battlefield` (CR 704.5e) while keeping `stackBearCopy` on `.stack`!
private def gUlCastBear : Game := mustApply gUl1 me (.cast bearCopyExId)

private def gUlAfterDecline : Game := mustApply gUlCastBear me .decline

private def strayGyCopyId : ObjectId := ⟨gUlAfterDecline.nextObjectId⟩

private def strayGyCopyObj : GameObject := {
  id := strayGyCopyId
  printed := freeInstDef
  owner := me
  zone := .graveyard me
  timestamp := gUlAfterDecline.timestamp + 1
  isCopy := true
}

private def gUlWithStrayGyCopy : Game :=
  gUlAfterDecline.record (GameEvent.created gUlAfterDecline.turnNumber me (gUlAfterDecline.snapshot strayGyCopyObj) (cause := testCause))

private def gUlAfterSba : Game := gUlWithStrayGyCopy.checkSBA

private def gUlResolvedBear : Game := gUlAfterSba.resolveTop

-- Also cast & resolve the instant copy (`instCopyExId`) + SBA check to verify non-permanent card copies cease to exist (CR 707.10a / 704.5e):
private def gUlResolvedInst : Game := (mustApply (mustApply gUl1 me (.cast instCopyExId)) me .decline).resolveTop.checkSBA

-- 6b. Targeted Aura spell fizzles to graveyard with `removedOnResolution` when target gains hexproof (CR 608.2b / 608.3b),
--     and *Secret Invasion* (`"Enchant creature you control"`) fizzles if target's controller changes to `opp`!
private def buffAuraDef : CardDef := aura "Phase17 Buff Aura" ManaCost.empty "Enchant creature"

private def gAu0 : Game := insertObject (addPermanent miniAfterDraw bear opp opp) buffAuraDef me (.hand me)

private def oppBearId := (gAu0.battlefield.filter (·.name == bear.name))[0]!.id

private def auHandId := (gAu0.player me).hand.back!

private def gAuCast : Game := mustApply (mustApply gAu0 me (.cast auHandId)) me (.target (.permanent oppBearId))

private def gAuHex : Game := gAuCast.createEffect
  (.layered (.objects #[oppBearId]) (.abilities { keywords := #[Keyword.hexproof] } .none) .untilEndOfTurn)
  (cause := some testCause)

private def gAuFizzled : Game := gAuHex.resolveTop

private def gSI0 : Game := insertObject (addPermanent (addPermanent miniAfterDraw bear me me) hero opp opp) secretInvasionDef17 me (.hand me)

private def myBearSI := (gSI0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id

private def siHandId := (gSI0.player me).hand.back!

private def gSICast0 : Game := mustApply gSI0 me (.cast siHandId)

private def gSICast1 : Game := mustApply gSICast0 me (.target (.permanent myBearSI))

private def gSIStolen : Game := (gSICast1.changeControl (gSICast1.object! myBearSI) opp (cause := some testCause)).resolveTop

#guard
  let exileCopyStateOk : Bool :=
    exCopies.size == 2 && exCopies.all (fun o => !o.printed.isToken && o.isCopy)
  let stackBearCopy := (gUlAfterSba.objects.filter (fun o => o.zone == .stack && o.name == bear.name))[0]!
  let stackAndSweptExileOk : Bool :=
    !stackBearCopy.printed.isToken &&
    stackBearCopy.isCopy &&
    !(gUlAfterSba.objects.any (fun o => o.zone == .exile && o.isCopy)) &&
    (gUlAfterSba.findObject? strayGyCopyId).isNone
  let bfBearCopy := (gUlResolvedBear.permanentsOf me).filter (fun o => o.name == bear.name && o.printed.isToken)
  let bfTokenCopyOk : Bool :=
    bfBearCopy.size == 1 && bfBearCopy[0]!.printed.isToken && !bfBearCopy[0]!.isCopy &&
    (gUlResolvedInst.player me).life == (gUl1.player me).life + 3 &&
    !(gUlResolvedInst.objects.any (fun o => o.isCopy))
  let preAuRes := gAuHex.events.size
  let auFizzleSlice := gAuFizzled.events.extract preAuRes gAuFizzled.events.size
  let auraHexproofFizzleOk : Bool :=
    !(gAuFizzled.permanentsOf me).any (·.name == "Phase17 Buff Aura") &&
    (gAuFizzled.player me).graveyard.any (fun id => (gAuFizzled.object! id).name == "Phase17 Buff Aura") &&
    auFizzleSlice.any (fun e => match e.change with | .rules (.stackObject (.removedOnResolution ..)) => true | _ => false)
  let oppHeroSI := (gSI0.battlefield.filter (fun o => o.name == hero.name && o.controller == some opp))[0]!.id
  let rejectOppCreatureOk : Bool :=
    match gSICast0.apply me (.target (.permanent oppHeroSI)) with
    | .error _ => true
    | .ok _ => false
  let secretInvasionCtrlOk : Bool :=
    rejectOppCreatureOk &&
    !(gSIStolen.permanentsOf me).any (·.name == secretInvasionDef17.name) &&
    (gSIStolen.player me).graveyard.any (fun id => (gSIStolen.object! id).name == secretInvasionDef17.name)
  mustHold "6a.exileCopyStateOk" exileCopyStateOk &&
  mustHold "6a.stackAndSweptExileOk" stackAndSweptExileOk &&
  mustHold "6a.bfTokenCopyOk" bfTokenCopyOk &&
  mustHold "6b.auraHexproofFizzleOk" auraHexproofFizzleOk &&
  mustHold "6b.secretInvasionCtrlOk" secretInvasionCtrlOk

#guard
  -- 6c. Multi-target `offerSpellRetarget` enforces distinct-target constraints (`twoCreaturesOrLandsYouControl`).
  let twoTargetInst : CardDef := {
    name := "Phase17 Dual Rally"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { targets := .twoCreaturesOrLandsYouControl, body := .noop } }
  }
  let gMT0 : Game := insertObject (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) samsonDef17 me me) twoTargetInst me (.hand me)
  let cA := (gMT0.battlefield.filter (·.name == bear.name))[0]!.id
  let cB := (gMT0.battlefield.filter (·.name == hero.name))[0]!.id
  let cC := (gMT0.battlefield.filter (·.name == "Phase17 Doc Samson"))[0]!.id
  let dtHand := (gMT0.player me).hand.back!
  let gMTCast : Game := mustApply (mustApply gMT0 me (.cast dtHand)) me (.targets #[.permanent cA, .permanent cB])
  let spId := gMTCast.stack.back!.objectId
  let gMTDupRejected : Game := mustApply (gMTCast.offerSpellRetarget me spId 1) me (.choosePermanents #[cA])
  let gMTChanged : Game := mustApply (gMTCast.offerSpellRetarget me spId 1) me (.choosePermanents #[cC])
  let retargetDistinctOk : Bool :=
    (gMTDupRejected.stackEntry? spId).map (·.targets) == some #[.permanent cA, .permanent cB] &&
    (gMTChanged.stackEntry? spId).map (·.targets) == some #[.permanent cA, .permanent cC]
  mustHold "6c.retargetDistinctOk" retargetDistinctOk &&
  mustHold "6.replay" ([gUl1, gUlAfterSba, gUlResolvedBear, gUlResolvedInst, gAuFizzled, gSIStolen, gMTDupRejected, gMTChanged].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G16

-- 7. CR 704.3 / 704.5j recursive `keepLegend` `preBf`, CR 610.3 post-departure `linkedExile` batch, CR 303.4f two-pass Aura entry, & *Worlds Within Worlds* batches.
namespace Part3G17

-- 7a. Recursive left-nested `.seq` in `keepLegend`: 3 simultaneous SBA actions alongside `chooseLegend` still preserve `preBf` LKI!
private def legWatcherAb : TriggeredAbility :=
  TriggeredAbility.mkTrigger .anotherCreatureOrPlaneswalkerYouControlDies { body := Instruction.gainLifeFixed 4 }

private def legDef17 : CardDef := { bear with name := "Phase17 Legend", supertypes := #[.legendary] }

private def zeroWatcher17 : CardDef := { creature "Phase17 Zero Watcher" ManaCost.empty #[.spirit] 0 0 with triggeredAbilities := #[legWatcherAb] }

private def strayAura17 : CardDef := aura "Phase17 Stray Aura" ManaCost.empty "Enchant creature"

private def gLeg0 : Game :=
  addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw legDef17 me me) legDef17 me me) zeroWatcher17 me me) strayAura17 me me

private def legs := gLeg0.battlefield.filter (·.name == "Phase17 Legend")

private def gLegPaused : Game := gLeg0.finishCleanupStepAfterDiscard

private def gLegResumed : Game := mustApply gLegPaused me (.keepLegend legs[0]!.id)

-- 7b. Post-departure `linkedExile` separate batch (CR 610.3): simultaneous board wipe commits departures in batch B1 and `linkedExile` returns in batch B2 (`B1 != B2`)!
private def jailerDef : CardDef := { name := "Phase17 Jailer", manaCost := ManaCost.empty, types := #[.enchantment] }

private def gLink0__s12 : Game := addPermanent (addPermanent miniAfterDraw jailerDef me me) hero me me

private def jailerId := (gLink0__s12.battlefield.filter (·.name == "Phase17 Jailer"))[0]!.id

private def heroWipeId := (gLink0__s12.battlefield.filter (·.name == hero.name))[0]!.id

private def gLink0 : Game := insertObject gLink0__s12 bear opp (.exile)

private def exiledBearId := (gLink0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gLink1 : Game := gLink0.changeObject jailerId (.pushLinkedExile exiledBearId)

private def wipeCause : EventCause := .oneShotEffect (some ⟨1701⟩) none (some me)

private def gWiped : Game :=
  gLink1.withBatch (some wipeCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! jailerId) "destroyed" (verb := some .destroy) (cause := some wipeCause)
    g.moveToOwnerGraveyard (g.object! heroWipeId) "destroyed" (verb := some .destroy) (cause := some wipeCause)

-- 7c. Two-pass simultaneous entry Aura `preBattlefield` check (`placeSearchedBatch`, CR 303.4f):
--     searching an Aura + creature onto an empty battlefield leaves the Aura in library (cannot attach to co-entering creature),
--     whereas with an existing creature on `preBf`, both enter in the same batch with the Aura attached to the pre-existing creature!
private def searchAuraDef : CardDef := aura "Phase17 Search Aura" ManaCost.empty "Enchant creature"

private def gSrchEmpty0 : Game := insertObject (insertObject miniAfterDraw bear me (.library me)) searchAuraDef me (.library me)

private def libE := (gSrchEmpty0.player me).library

private def srchAuraE := libE.back!

private def srchBearE := libE[libE.size - 2]!

private def gSrchEmpty1 : Game := gSrchEmpty0.placeSearchedBatch me #[srchBearE, srchAuraE] false (cause := some testCause)

private def gSrchHost0 : Game := insertObject (insertObject (addPermanent miniAfterDraw hero me me) bear me (.library me)) searchAuraDef me (.library me)

private def libH := (gSrchHost0.player me).library

private def srchAuraH := libH.back!

private def srchBearH := libH[libH.size - 2]!

private def gSrchHost1 : Game := gSrchHost0.placeSearchedBatch me #[srchBearH, srchAuraH] false (cause := some testCause)

#guard
  let gyBeforeLeg := (gLeg0.player me).graveyard.size
  let nestedSeqPausedOk : Bool :=
    gLegPaused.tasks.size >= 2 &&
    gLegPaused.tasks.any (fun | .work (.finishSbaSweep ..) => true | _ => false)
  -- `zeroWatcher17` died in stage 0 yet still saw the unkept `Phase17 Legend` die via recursive `findSweepPreBf?`!
  let legNestedSeqOk : Bool :=
    nestedSeqPausedOk &&
    gLegResumed.stack.size == 1 &&
    (gLegResumed.player me).graveyard.size == gyBeforeLeg + 3
  let preWipeIdx := gLink1.events.size
  let wipeSlice := gWiped.events.extract preWipeIdx gWiped.events.size
  let destroyBatches := wipeSlice.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .battlefield (.graveyard _) _ _ _ _)) => e.batch
    | _ => none
  let returnBatches := wipeSlice.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .exile .battlefield _ _ _ _)) => e.batch
    | _ => none
  let linkedExileSeparateBatchOk : Bool :=
    destroyBatches.size == 2 &&
    destroyBatches[0]! == destroyBatches[1]! &&
    returnBatches.size == 1 &&
    returnBatches[0]! != destroyBatches[0]! &&
    (gWiped.permanentsOf opp).any (·.name == bear.name)
  let emptyPreBfAuraStaysOk : Bool :=
    (gSrchEmpty1.permanentsOf me).any (·.name == bear.name) &&
    !(gSrchEmpty1.permanentsOf me).any (·.name == "Phase17 Search Aura") &&
    (gSrchEmpty1.object! srchAuraE).zone == .library me
  let preHostId := (gSrchHost0.battlefield.filter (·.name == hero.name))[0]!.id
  let preSrchIdx := gSrchHost0.events.size
  let srchBatches := (gSrchHost1.events.extract preSrchIdx gSrchHost1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) .battlefield _ _ _ _)) => e.batch
    | _ => none
  let enteredSearchAura := (gSrchHost1.permanentsOf me).filter (·.name == "Phase17 Search Aura")
  let hostPreBfAuraAttachesOk : Bool :=
    srchBatches.size == 2 && srchBatches[0]! == srchBatches[1]! &&
    enteredSearchAura.size == 1 && enteredSearchAura[0]!.attachedTo == some preHostId
  mustHold "7a.legNestedSeqOk" legNestedSeqOk &&
  mustHold "7b.linkedExileSeparateBatchOk" linkedExileSeparateBatchOk &&
  mustHold "7c.emptyPreBfAuraStaysOk" emptyPreBfAuraStaysOk &&
  mustHold "7c.hostPreBfAuraAttachesOk" hostPreBfAuraAttachesOk

#guard
  -- 7d. *Worlds Within Worlds* (`worldsDef17`): creatures from hand, exiled cards to hand, and exiling the spell commit in 3 distinct batches!
  let gWWW0 : Game := insertObject (insertObject (addPermanent miniAfterDraw bear me me) hero me (.hand me)) worldsDef17 me (.hand me)
  let wwwHand := (gWWW0.player me).hand.back!
  let heroInHand := ((gWWW0.player me).hand.filter (fun id => (gWWW0.object! id).name == hero.name))[0]!
  let gWWWCast : Game := mustApply gWWW0 me (.cast wwwHand)
  let preWWWRes := gWWWCast.events.size
  let gWWWPrmpt : Game := gWWWCast.resolveTop
  let gWWWAfterMe : Game :=
    match gWWWPrmpt.pending with
    | .resolutionChoice p (.chooseObjects { action := .resumeInterp, liveZone? := some .hand, .. }) =>
      mustApply gWWWPrmpt p (.choosePermanents #[heroInHand])
    | _ => gWWWPrmpt
  let gWWWDone : Game :=
    match gWWWAfterMe.pending with
    | .resolutionChoice p (.chooseObjects { action := .resumeInterp, liveZone? := some .hand, .. }) =>
      mustApply gWWWAfterMe p .decline
    | _ => gWWWAfterMe
  let wwwSlice := gWWWDone.events.extract preWWWRes gWWWDone.events.size
  let bPutHandToBf := wwwSlice.findSome? fun e =>
    match e.change with | .rules (.zone (.moved _ _ (.hand _) .battlefield ..)) => e.batch | _ => none
  let bExileToHand := wwwSlice.findSome? fun e =>
    match e.change with | .rules (.zone (.moved _ _ .exile (.hand _) ..)) => e.batch | _ => none
  let bSpellToExile := wwwSlice.findSome? fun e =>
    match e.change with | .rules (.zone (.moved _ _ .stack .exile ..)) => e.batch | _ => none
  let wwwThreeBatchesOk : Bool :=
    bPutHandToBf.isSome && bExileToHand.isSome && bSpellToExile.isSome &&
    bPutHandToBf != bExileToHand && bExileToHand != bSpellToExile && bPutHandToBf != bSpellToExile &&
    gWWWDone.objects.any (fun o => o.name == worldsDef17.name && o.zone == .exile)
  mustHold "7d.wwwThreeBatchesOk" wwwThreeBatchesOk &&
  mustHold "7.replay" ([gLegPaused, gLegResumed, gWiped, gSrchEmpty1, gSrchHost1, gWWWDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G17

-- 8. CR 800.4 `mayThen` departure decline & pregame concessions, silent cleanup `beginTurn`, and step/phase `EffectDuration` expiry.
namespace Part3G18

private def leylinesDef : CardDef := {
  name := "Phase17 Leyline"
  manaCost := ManaCost.ofGeneric 4
  types := #[.enchantment]
  deckLimitOverride := some .unlimited
  staticAbilities := #[.mayBeginOnBattlefield]
}

private def leylineDeck : Array CardDef := Array.replicate 60 leylinesDef

private def threePregameCfg : StartConfig := {
  seats := #[
    { name := "Chandra", deck := leylineDeck },
    { name := "Nissa", deck := leylineDeck },
    { name := "Liliana", deck := testGreenDeck }
  ]
  format := .constructed
  seed := 17
  startingPlayer := some 0
}

private def gPre0 : Game :=
  match Start.start threePregameCfg with
  | .ok g => g
  | .error e => panic! e

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

-- 8a1. `p0` concedes during `declareMulligan` -> `p1` and `p2` keep, `p1` gets `.beginOnBattlefield`, and Turn 1 starts with `activePlayer == p1`!
private def gPre1 : Game := gPre0.concede p0

private def gPre2 : Game := keepOpeningHands gPre1 20

private def gPre3 : Game :=
  Id.run do
    let mut g := gPre2
    let mut fuel := 25
    while fuel > 0 do
      fuel := fuel - 1
      match g.pending with
      | .resolutionChoice q (.chooseBool _ _ _ _ (.beginOnBattlefield _) ..) => g := mustApply g q .accept
      | _ => fuel := 0
    return g

-- 8a2. `p0` keeps through mulligans so `.beginOnBattlefield` opens for `p0`, THEN `p0` concedes during `.beginOnBattlefield`!
private def gPreB0 : Game := keepOpeningHands gPre0 20

private def gPreB1 : Game := gPreB0.concede p0

private def gPreB2 : Game :=
  Id.run do
    let mut g := gPreB1
    let mut fuel := 25
    while fuel > 0 do
      fuel := fuel - 1
      match g.pending with
      | .resolutionChoice q (.chooseBool _ _ _ _ (.beginOnBattlefield _) ..) => g := mustApply g q .decline
      | _ => fuel := 0
    return g

-- 8a3. `mayThen` departure decline (CR 800.4f): `p2` conceding on `Pending.mayPayGeneric p2 ...` inside a sequence
--      declines `"If you do"` (so `p1` does NOT lose 5 life)!
private def maySeqAb : TriggeredAbility :=
  TriggeredAbility.ofPattern .thisEnters (.seq #[
    Instruction.may .you (some (CostSpec.ofGeneric 1)) (Instruction.loseLifeFixed 5 .opponents),
    Instruction.gainLifeFixed 2
  ])

private def gMay0 : Game := (addPermanent gPreB2 bear p1 p1).addMana p2 .colorless 1 (cause := some testCause)

private def bP1 := (gMay0.battlefield.filter (fun o => o.name == bear.name && o.controller == some p1))[0]!.id

private def gMaySt : Game := gMay0.putTriggeredAbilityOnStack p2 (gMay0.object! bP1) maySeqAb "enters"
  (eventCause := some testCause)

private def gMayPrompt : Game := gMaySt.resolveTop

private def gMayConceded : Game := gMayPrompt.concede p2

-- 8b. Silent cleanup `finishPostSbaCleanup false` routes through `beginTurn` and expires `.untilNextTurnOf opp`!
private def gProt0 : Game := (miniAfterDraw.createEffect (.protectionFromEverything opp) (cause := some testCause)).createEffect
  (.lifeCantChange opp) (cause := some testCause)

private def gProtNextTurn : Game := gProt0.finishPostSbaCleanup false

#guard
  let pregameConcedeMulliganOk : Bool :=
    (gPre3.player p0).leftTheGame &&
    gPre3.activePlayer == p1 &&
    gPre3.turnNumber == 1 &&
    (gPre3.permanentsOf p1).any (·.name == "Phase17 Leyline")
  let p0PromptedBeginOk : Bool :=
    match gPreB0.pending with
    | .resolutionChoice q (.chooseBool _ _ _ _ (.beginOnBattlefield _) ..) => q == p0
    | _ => false
  let pregameConcedeBeginOk : Bool :=
    p0PromptedBeginOk &&
    gPreB2.pending == .none &&
    gPreB2.activePlayer == p1 &&
    gPreB2.turnNumber == 1
  let p1LifeBefore := (gMayPrompt.player p1).life
  let mayLeaveDeclinedOk : Bool := (gMayConceded.player p1).life == p1LifeBefore
  let protBeforeOk : Bool :=
    gProt0.activeEffects.any (fun (_, e) => match e with | .playerRule q .protectionFromEverything (.untilNextTurnOf _) => q == opp | _ => false)
  let silentCleanupExpiredOk : Bool :=
    protBeforeOk &&
    gProtNextTurn.activePlayer == opp &&
    !gProtNextTurn.activeEffects.any (fun (_, e) =>
      match e with
      | .playerRule _ .protectionFromEverything _ | .playerRule _ .lifeCantChange _ => true
      | _ => false) &&
    gProtNextTurn.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.continuousEffect (.expired ..)), some (.turnBased .expireAtStepBegin) => true
      | _, _ => false)
  mustHold "8a1.pregameConcedeMulliganOk" pregameConcedeMulliganOk &&
  mustHold "8a2.pregameConcedeBeginOk" pregameConcedeBeginOk &&
  mustHold "8a3.mayLeaveDeclinedOk" mayLeaveDeclinedOk &&
  mustHold "8b.silentCleanupExpiredOk" silentCleanupExpiredOk

#guard
  -- 8c. Step/phase `EffectDuration` expiry (`CR 500.4–5 / 511.2 / 611.2a`):
  let gDur0 : Game := addPermanent miniAfterDraw bear me me
  let dBear := (gDur0.battlefield.filter (·.name == bear.name))[0]!.id
  let eUpkeepEnd : ContinuousEffectSpec := .layered (.objects #[dBear]) (.ptModify 1 1) (.untilEndOfStepOrPhase (.step .upkeep))
  let eMainBegin : ContinuousEffectSpec := .layered (.objects #[dBear]) (.ptModify 2 2) (.untilStepOrPhase (.phase .precombatMain))
  let eEndCombat : ContinuousEffectSpec := .layered (.objects #[dBear]) (.ptModify 3 3) (.untilEndOfCombat)
  let eNextTurnEnd : ContinuousEffectSpec := .layered (.objects #[dBear]) (.ptModify 4 4) (.untilEndOfNextTurnOf me)
  let gDur1 : Game := (((gDur0.createEffect eUpkeepEnd (cause := some testCause)).createEffect
    eMainBegin (cause := some testCause)).createEffect
    eEndCombat (cause := some testCause)).createEffect
    eNextTurnEnd (cause := some testCause)
  let pStart := gDur1.power (gDur1.object! dBear) -- 2 + 1 + 2 + 3 + 4 = 12
  let gDur2 : Game := gDur1.recordStepEnded .upkeep
  let pAfterUpkeepEnd := gDur2.power (gDur2.object! dBear) -- 11
  let gDur3 : Game := gDur2.recordPhaseBegan .precombatMain
  let pAfterMainBegin := gDur3.power (gDur3.object! dBear) -- 9
  let gDur4 : Game := gDur3.recordPhaseEnded .combat
  let pAfterCombatEnd := gDur4.power (gDur4.object! dBear) -- 6 (2 + 4)
  -- `clearEOT` on THIS turn does NOT expire `.untilEndOfNextTurnOf me` (`hasTurnBegunSince` is false),
  -- then after `turnBegan` for `me`, `clearEOT` DOES expire `.untilEndOfNextTurnOf me`!
  let gDur5 : Game := gDur4.clearEOT
  let pAfterThisEot := gDur5.power (gDur5.object! dBear) -- still 6!
  let gDur6 : Game := (gDur5.record (GameEvent.turnBegan (gDur5.turnNumber + 1) me)).clearEOT
  let pAfterNextTurnEot := gDur6.power (gDur6.object! dBear) -- back to 2!
  let durationsOk : Bool :=
    pStart == 12 &&
    pAfterUpkeepEnd == 11 &&
    pAfterMainBegin == 9 &&
    pAfterCombatEnd == 6 &&
    pAfterThisEot == 6 &&
    pAfterNextTurnEot == 2
  mustHold "8c.durationsOk" durationsOk &&
  mustHold "8.replay" ([gPre3, gPreB2, gMayConceded, gProtNextTurn, gDur2, gDur3, gDur4, gDur5, gDur6].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G18

-- 9. PR #602 review regression guards:
--    (a) Post-choice return logs in `runLinkedExileBatch`, `returnLinkedExileLoop`, and `finishWorldsWithinWorldsTail`.
--    (b) `tricksterLibrary` concession by `caster` clears the prompt and leaves the creature on `.battlefield` (CR 800.4a/g/h).
--    (c) `commitEnteringAttackItems` (`applyPut` `.revealed`) checks entering Auras against `preBattlefield` (CR 303.4f).
namespace Part3G19

-- 9a1. `runLinkedExileBatch` & `returnLinkedExileLoop` with competing `.exileInsteadOfGraveyard` replacements:
--      neither logs `"returns to ...'s graveyard"` while paused OR when redirected to `.exile`,
--      and BOTH log `"returns to ...'s graveyard"` post-choice when the graveyard move actually succeeds!
private def gLnk0 : Game := insertObject (insertObject (addPermanent miniAfterDraw hero opp opp) bear me .exile) bear me .exile

private def oppSrc := (gLnk0.battlefield.filter (fun o => o.name == hero.name && o.controller == some opp))[0]!.id

private def exBearIds := (gLnk0.objects.filter (fun o => o.name == bear.name && o.zone == .exile)).map (·.id)

private def exGy1 := exBearIds[0]!

private def exGy2 := exBearIds[1]!

private def gLnk1 : Game := (gLnk0.changeObject exGy1 (.returnToZone (some (.graveyard me)))).changeObject
  exGy2 (.returnToZone (some (.graveyard me)))

private def idRep1A : ReplacementId := { kind := .finalityCounterExile, object := some exGy1 }

private def idRep1B : ReplacementId := { kind := .exileOppDeath, object := some exGy1 }

private def idRep2A : ReplacementId := { kind := .finalityCounterExile, object := some exGy2 }

private def idRep2B : ReplacementId := { kind := .exileOppDeath, object := some exGy2 }

private def gLnkRedir : Game := ((gLnk1.createEffect
  (.replacement { id := idRep1A, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some exGy1) false })
  (cause := some testCause)).createEffect
  (.replacement { id := idRep1B, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some exGy1) false })
  (cause := some testCause))

private def gBatchPaused : Game := gLnkRedir.returnLinkedExileMoves #[exGy1]

private def gBatchRedirDone : Game := mustApply gBatchPaused me (.chooseReplacement idRep1A)

-- Scope the two competing replacements on `exGy2` to `oppSrc` so removing `oppSrc` while paused lets the resumed move enter `.graveyard me`!
private def gLnkLoop0 : Game := ((gLnk1.createEffect
  (.replacement { id := idRep2A, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some exGy2) false }
    (.whileSourceOnBattlefield oppSrc))
  (cause := some testCause)).createEffect
  (.replacement { id := idRep2B, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some exGy2) false }
    (.whileSourceOnBattlefield oppSrc))
  (cause := some testCause))

private def gLoopPaused : Game := gLnkLoop0.withBatch none fun g => g.returnLinkedExileLoop #[exGy2]

private def gLoopSrcGone : Game := gLoopPaused.expireWhileSourceEffects oppSrc

private def gLoopGyDone : Game := mustApply gLoopSrcGone me (.chooseReplacement idRep2A)

-- 9a2. Hand return across an active `Pending.chooseReplacement` in `runLinkedExileBatch`, `returnLinkedExileLoop`, and `finishWorldsWithinWorldsTail`:
private def gHand0 : Game := insertObject (insertObject gLnkRedir hero me .exile) bear me .exile

private def exHeroHand := (gHand0.objects.filter (fun o => o.name == hero.name && o.zone == .exile))[0]!.id

private def exWWWHand := (gHand0.objects.filter (fun o => o.name == bear.name && o.zone == .exile)).back!.id

private def gHand1 : Game := gHand0.changeObject exHeroHand (.returnToZone (some (.hand me)))

private def gDummyPause : Game := gHand1.returnLinkedExileMoves #[exGy1]

private def gWWWPaused : Game :=
  gDummyPause.chainTask (.interp {
    ctx := { controller := me }
    queue := #[]
    stack := #[.afterMoveLoop #[exWWWHand] (.hand .owner) .returnToHand {} testCause]
  })

private def gWWWResumed : Game := mustApply gWWWPaused me (.chooseReplacement idRep1A)

private def gLoopHandPaused : Game := gHand1.withBatch none fun g =>
  g.returnLinkedExileLoop #[exGy1, exHeroHand]

private def gLoopHandResumed : Game := mustApply gLoopHandPaused me (.chooseReplacement idRep1A)

-- 9b. `tricksterLibrary`: `caster` conceding while `q` is choosing clears `pending` and leaves `q`'s creature on `.battlefield`!
private def threeCfg9 : StartConfig := {
  seats := #[
    { name := "Caster", deck := testGreenDeck },
    { name := "Owner", deck := testGreenDeck },
    { name := "Third", deck := testGreenDeck }
  ]
  format := .constructed
  seed := 19
  startingPlayer := some 0
}

private def gTr0 : Game :=
  match Start.start threeCfg9 with
  | .ok g => (keepOpeningHands g 20).advanceStep
  | .error e => panic! e

private def trCaster : PlayerId := ⟨0⟩

private def trOwner : PlayerId := ⟨1⟩

private def gTr1 : Game := addPermanent gTr0 bear trOwner trOwner

private def trBear := (gTr1.battlefield.filter (fun o => o.name == bear.name && o.owner == trOwner))[0]!.id

private def gTrPrompt : Game := gTr1.change (.pending (.resolutionChoice trOwner
  (.chooseOption (.mode (.interp true "second from the top" (some trBear) false 0 (some trCaster))
    #[0, 1] "choose second from the top (mode 1) or bottom (mode 2)"))))

private def gTrConceded : Game := gTrPrompt.concede trCaster

-- 9c. `commitEnteringAttackItems` (`applyPut` `.revealed`): Aura checks `preBattlefield` per CR 303.4f!
private def revAuraDef : CardDef := aura "Phase17 Revealed Aura" ManaCost.empty "Enchant creature"

-- 9c1. Empty `preBf`: revealed `[bear, revAuraDef]` leaves `revAuraDef` in `.library me` (does not enter unattached & die)!
private def gRevE0 : Game := insertObject (insertObject miniAfterDraw bear me (.library me)) revAuraDef me (.library me)

private def libRevE := (gRevE0.player me).library

private def revAuraE := libRevE.back!

private def revBearE := libRevE[libRevE.size - 2]!

private def putRevealedEff : Effect := { body := .moveZone (.stepObjects ⟨0⟩) (.battlefield .controller) .put {} }

private def gRevE1 : Game :=
  (gRevE0.change (.pushContinuationFrame { stepEnv := #[(⟨0⟩, { objects := #[revBearE, revAuraE], succeeded := true })] })).applyEffect
    me putRevealedEff #[]

-- 9c2. Non-empty `preBf` with `hero`: revealed `[bear, revAuraDef]` attaches `revAuraDef` to `hero` in the same batch!
private def gRevH0 : Game := insertObject (insertObject (addPermanent miniAfterDraw hero me me) bear me (.library me)) revAuraDef me (.library me)

private def libRevH := (gRevH0.player me).library

private def revAuraH := libRevH.back!

private def revBearH := libRevH[libRevH.size - 2]!

private def gRevH1 : Game :=
  (gRevH0.change (.pushContinuationFrame { stepEnv := #[(⟨0⟩, { objects := #[revBearH, revAuraH], succeeded := true })] })).applyEffect
    me putRevealedEff #[]

-- 9c3. Paused `commitEnteringAttackItems` on empty `preBf`: co-entering `asEntersChooseOddEven` creature pausing first still keeps `preBf` empty for the Aura!
private def oddCreature9 : CardDef := { bear with name := "Phase17 Odd Striker", staticAbilities := #[.asEntersChooseOddEven] }

private def gPauseEnt0 : Game := insertObject (insertObject miniAfterDraw oddCreature9 me (.hand me)) revAuraDef me (.hand me)

private def hPause := (gPauseEnt0.player me).hand

private def pauseAura := hPause.back!

private def pauseOdd := hPause[hPause.size - 2]!

private def itemOdd : EnteringAttackItem := .card pauseOdd me me false false #[] [] .putOntoBattlefield #[]

private def itemAura : EnteringAttackItem := .card pauseAura me me false false #[] [] .putOntoBattlefield #[]

private def gPauseEnt1 : Game := gPauseEnt0.commitEnteringAttackItems #[(itemOdd, none), (itemAura, none)] (cause := some testCause)

private def gPauseEntDone : Game := mustApply gPauseEnt1 me (.chooseMode 0)

#guard
  let logBeforeBatch := gLnkRedir.log.size
  let batchNoPrematureOrFalseLogOk : Bool :=
    !(gBatchPaused.log.extract logBeforeBatch gBatchPaused.log.size).any (·.contains "returns to") &&
    !(gBatchRedirDone.log.extract logBeforeBatch gBatchRedirDone.log.size).any (·.contains "returns to") &&
    (gBatchRedirDone.followMovedToZone? exGy1 (· == .exile)).isSome
  let logBeforeLoop := gLnkLoop0.log.size
  let loopPausedNoLogOk : Bool :=
    !(gLoopPaused.log.extract logBeforeLoop gLoopPaused.log.size).any (·.contains "returns to")
  let loopPostChoiceGyLogsOk : Bool :=
    loopPausedNoLogOk &&
    (gLoopGyDone.followMovedToZone? exGy2 (· == .graveyard me)).isSome &&
    (gLoopGyDone.log.extract logBeforeLoop gLoopGyDone.log.size).any (fun s =>
      s.contains "returns to " && s.contains "'s graveyard")
  -- Chain unified `.afterMoveLoop` (returning exiled card to owner's hand) behind `gDummyPause`'s `Pending.chooseReplacement`:
  let logBeforeWWW := gDummyPause.log.size
  let wwwNoEarlyLogOk : Bool :=
    !(gWWWPaused.log.extract logBeforeWWW gWWWPaused.log.size).any (·.contains "returns to")
  let wwwPostChoiceLogOk : Bool :=
    wwwNoEarlyLogOk &&
    (gWWWResumed.followMovedToZone? exWWWHand (· == .hand me)).isSome &&
    (gWWWResumed.log.extract logBeforeWWW gWWWResumed.log.size).any (·.contains "'s hand")
  let logBeforeLoopHand := gHand1.log.size
  let loopHandNoEarlyLogOk : Bool :=
    !(gLoopHandPaused.log.extract logBeforeLoopHand gLoopHandPaused.log.size).any (·.contains "returns to")
  let loopHandPostChoiceOk : Bool :=
    loopHandNoEarlyLogOk &&
    (gLoopHandResumed.followMovedToZone? exHeroHand (· == .hand me)).isSome &&
    (gLoopHandResumed.log.extract logBeforeLoopHand gLoopHandResumed.log.size).any (·.contains s!"{hero.name} returns to {(gLoopHandResumed.player me).name}'s hand")
  mustHold "9a1.batchNoPrematureOrFalseLogOk" batchNoPrematureOrFalseLogOk &&
  mustHold "9a1.loopPostChoiceGyLogsOk" loopPostChoiceGyLogsOk &&
  mustHold "9a2.wwwPostChoiceLogOk" wwwPostChoiceLogOk &&
  mustHold "9a2.loopHandPostChoiceOk" loopHandPostChoiceOk

#guard
  let gTrNoopHelper : Game := gTrConceded.applyEffect trCaster Effect.ownerPutsLibraryThenConnive #[Target.permanent trBear]
  let tricksterCasterLeaveOk : Bool :=
    (gTrConceded.player trCaster).leftTheGame &&
    gTrConceded.pending == .none &&
    (gTrConceded.findObject? trBear).any (·.isOnBattlefield) &&
    !(gTrConceded.player trOwner).library.contains trBear &&
    (gTrNoopHelper.findObject? trBear).any (·.isOnBattlefield)
  let revEmptyAuraStaysOk : Bool :=
    (gRevE1.permanentsOf me).any (·.name == bear.name) &&
    !(gRevE1.permanentsOf me).any (·.name == "Phase17 Revealed Aura") &&
    (gRevE1.object! revAuraE).zone == .library me &&
    !(gRevE1.player me).graveyard.any (fun id => (gRevE1.object! id).name == "Phase17 Revealed Aura")
  let preHeroId := (gRevH0.battlefield.filter (·.name == hero.name))[0]!.id
  let preRevHIdx := gRevH0.events.size
  let revHBatches := (gRevH1.events.extract preRevHIdx gRevH1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) .battlefield _ _ _ _)) => e.batch
    | _ => none
  let enteredRevAura := (gRevH1.permanentsOf me).filter (·.name == "Phase17 Revealed Aura")
  let revHostAuraAttachesOk : Bool :=
    revHBatches.size == 2 && revHBatches[0]! == revHBatches[1]! &&
    enteredRevAura.size == 1 && enteredRevAura[0]!.attachedTo == some preHeroId
  mustHold "9b.tricksterCasterLeaveOk" tricksterCasterLeaveOk &&
  mustHold "9c1.revEmptyAuraStaysOk" revEmptyAuraStaysOk &&
  mustHold "9c2.revHostAuraAttachesOk" revHostAuraAttachesOk

#guard
  let pausedPreBfPreservedOk : Bool :=
    gPauseEntDone.pending == .none &&
    (gPauseEntDone.permanentsOf me).any (·.name == "Phase17 Odd Striker") &&
    !(gPauseEntDone.permanentsOf me).any (·.name == "Phase17 Revealed Aura") &&
    (gPauseEntDone.object! pauseAura).zone == .hand me
  mustHold "9c3.pausedPreBfPreservedOk" pausedPreBfPreservedOk

#guard
  mustHold "9.replay" ([gBatchPaused, gBatchRedirDone, gLoopPaused, gLoopGyDone, gWWWPaused, gWWWResumed,
      gLoopHandPaused, gLoopHandResumed, gTrConceded, gRevE1, gRevH1, gPauseEnt1, gPauseEntDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G19

end Phase17EventAlignment

end Mtg.Engine.EventTests
