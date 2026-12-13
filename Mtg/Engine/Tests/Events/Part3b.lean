import Mtg.Engine.Agent
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part3d.lean
namespace Mtg.Engine.EventTests.Shard1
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part3e.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase20EventAlignment

def opp20 : PlayerId := ⟨1⟩

private def mkThreePlayer20 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant20 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. Unified CR 303.4f–g,i `.asEntersAttachAura` across multi-card (`returnLinkedExile`),
--    token (`createToken`), CR 616.1c–d (`entersAsCopy` / `entersBackFaceUp`) Aura entries,
--    and Adventure spell copies (`obj.isCopy` ceasing to exist on `.stack` without `.playPermission`, CR 704.5e / 707.10 / 716.3d).
namespace Part3G37

private def testAura20 : CardDef := aura "Phase20 Aura" (ManaCost.ofColor .green) "Enchant creature"

private def auraTokenDef20 : CardDef := { testAura20 with name := "Phase20 Aura Token", isToken := true }

-- 1a. Multi-card `returnLinkedExile`: returning an Aura + a creature simultaneously when 2 hosts exist prompts `.asEntersAttachAura`!
private def gRet0 : Game :=
  addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20)
    { bear with name := "Phase20 Jailer" } me me

private def hostA := (gRet0.battlefield.filter (·.name == bear.name))[0]!.id

private def hostB := (gRet0.battlefield.filter (·.name == hero.name))[0]!.id

private def jailerId := (gRet0.battlefield.filter (·.name == "Phase20 Jailer"))[0]!.id

private def gRet1 : Game := insertObject (insertObject gRet0 testAura20 me .exile) { bear with name := "Phase20 Returned Bear" } me .exile

private def exAuraId := (gRet1.objects.filter (fun o => o.name == "Phase20 Aura" && o.zone == .exile))[0]!.id

private def exBearId := (gRet1.objects.filter (fun o => o.name == "Phase20 Returned Bear" && o.zone == .exile))[0]!.id

private def gRet2 : Game := gRet1.changeObject jailerId (.linkedExile #[exAuraId, exBearId])

private def gRetPrompt : Game := gRet2.returnLinkedExileMoves (gRet2.object! jailerId).linkedExile

private def gRetDone : Game :=
  match gRetPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostB) |>.getD cs[0]!
    mustApply gRetPrompt me (.chooseReplacement pick)
  | _ => gRetPrompt

-- 1b. Token Aura via `createToken`: 0 hosts -> does NOT enter `.battlefield`; 2 hosts -> prompts `.asEntersAttachAura`!
private def _h14 := miniAfterDraw.createToken me auraTokenDef20 (cause := some testCause)
private def gTokZero := _h14.1

private def gTokTwo0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20

private def tokHostB := (gTokTwo0.battlefield.filter (·.name == hero.name))[0]!.id

private def _h17 := gTokTwo0.createToken me auraTokenDef20 (cause := some testCause)
private def gTokPrompt := _h17.1

private def gTokDone : Game :=
  match gTokPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB) |>.getD cs[0]!
    mustApply gTokPrompt me (.chooseReplacement pick)
  | _ => gTokPrompt

-- 1c. CR 616.1c–d: non-Aura entering as a copy of `testAura20` (and DFC entering back-face-up as Aura) prompts `.asEntersAttachAura`!
private def gCopyAura0 : Game :=
  (insertObject gTokTwo0 bear me (.hand me)).createEffect
    (.replacement { id := { kind := .entersAsCopy }, affectedPlayer := me, kind := .entersAsCopy none testAura20 } .untilEndOfTurn)
    (cause := some testCause)

private def handBearId := (gCopyAura0.player me).hand.back!

private def _h22 := gCopyAura0.putOntoBattlefield handBearId me (cause := some testCause)
private def gCopyAuraPrompt := _h22.1

private def gCopyAuraDone : Game :=
  match gCopyAuraPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostA) |>.orElse
      (fun _ => cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB)) |>.getD cs[0]!
    mustApply gCopyAuraPrompt me (.chooseReplacement pick)
  | _ => gCopyAuraPrompt

private def dfcBackAura : CardDef := { bear with name := "Phase20 Front Creature", otherFace := some testAura20 }

private def gBackZero0 : Game :=
  (insertObject miniAfterDraw dfcBackAura me (.graveyard me)).createEffect
    (.replacement { id := { kind := .entersBackFaceUp }, affectedPlayer := me, kind := .entersBackFaceUp none } .untilEndOfTurn)
    (cause := some testCause)

private def backGyId := (gBackZero0.player me).graveyard.back!

private def _h27 := gBackZero0.putOntoBattlefield backGyId me (cause := some testCause)
private def gBackZeroDone := _h27.1

#guard
  let retPromptOk :=
    match gRetPrompt.pending with
    | .chooseReplacement p cs =>
      p == me && cs.any (fun r => r.kind == .asEntersAttachAura hostB)
    | _ => false
  let multiReturnAuraOk : Bool :=
    retPromptOk &&
    gRetDone.pending == .none &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo == some hostB) &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Returned Bear")
  let tokenAuraOk : Bool :=
    !gTokZero.battlefield.any (·.name == "Phase20 Aura Token") &&
    (match gTokPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gTokDone.battlefield.any (fun o => o.name == "Phase20 Aura Token" && o.attachedTo == some tokHostB)
  let copyAndBackAuraOk : Bool :=
    (match gCopyAuraPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gCopyAuraDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo.isSome) &&
    (gBackZeroDone.object! backGyId).zone == .graveyard me &&
    !gBackZeroDone.battlefield.any (·.name == "Phase20 Aura")
  mustHold "1a.multiReturnAuraOk" multiReturnAuraOk &&
  mustHold "1b.tokenAuraOk" tokenAuraOk &&
  mustHold "1c.copyAndBackAuraOk" copyAndBackAuraOk

#guard
  -- 1d. Adventure spell copy (`obj.isCopy == true`) resolving ceases to exist on `.stack` without `.playPermission` (CR 704.5e / 707.10 / 716.3d)!
  let advSpellFace : SubFace := {
    kind := .adventure
    name := "Phase20 Adv Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let advCardDef : CardDef := { bear with name := "Phase20 Adventurer", subFaces := #[advSpellFace] }
  let gAdv0 : Game := insertObject miniAfterDraw advCardDef me (.hand me)
  let advHandId := (gAdv0.player me).hand.back!
  let gAdvCast : Game := mustApply gAdv0 me (.castAdventure advHandId)
  let origAdvObj := gAdvCast.object! gAdvCast.stack.back!.objectId
  let (gAdvCopied, copyAdvId?) := gAdvCast.copyStackSpellWithId origAdvObj me
  let copyAdvId := copyAdvId?.getD ⟨0⟩
  let preCopyResEffects := gAdvCopied.activeEffects.size
  let gAdvCopyResolved : Game := gAdvCopied.resolveTop
  let gAdvOrigResolved : Game := gAdvCopyResolved.resolveTop
  let adventureCopyOk : Bool :=
    copyAdvId?.isSome &&
    (gAdvCopyResolved.findObject? copyAdvId).isNone &&
    gAdvCopyResolved.activeEffects.size == preCopyResEffects &&
    gAdvOrigResolved.objects.any (fun o => o.name == "Phase20 Adventurer" && o.zone == .exile && (gAdvOrigResolved.playPermission o).isSome)
  mustHold "1d.adventureCopyOk" adventureCopyOk &&
  mustHold "1.replay" ([gRetPrompt, gRetDone, gTokZero, gTokPrompt, gTokDone, gCopyAuraPrompt, gCopyAuraDone, gBackZeroDone, gAdvCopied, gAdvCopyResolved, gAdvOrigResolved].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G37

-- 2. CR 607.2a `leaveTriggerExile` vs CR 610.3 `linkedExile` (`exileSearchedLinkedLoop`),
--    departed-source LKI on `onLeaveReturnExiled`, `returnLinkedExileToHand`, and Currency Converter `.currencyReturn`.
#guard
  -- 2a. `exileSearchedLinkedLoop` stores `leaveTriggerExile` (NOT `linkedExile`), so source departure does NOT auto-return onto `.battlefield`!
  let gEx0 : Game := addPermanent (insertObject miniAfterDraw plains me (.library me)) { name := "Phase20 Saga Box", types := #[.enchantment] } me me
  let sagaSrcId := (gEx0.battlefield.filter (·.name == "Phase20 Saga Box"))[0]!.id
  let libPlainsId := (gEx0.player me).library.back!
  let gEx1 : Game := gEx0.exileSearchedLinkedLoop me #[libPlainsId] (some sagaSrcId) (cause := some testCause)
  let exPlainsId := (gEx1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let sagaObj1 := gEx1.object! sagaSrcId
  let (gSagaGone, _) := gEx1.move sagaSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let leaveTriggerVsLinkedOk : Bool :=
    sagaObj1.leaveTriggerExile == #[exPlainsId] &&
    sagaObj1.linkedExile.isEmpty &&
    (gSagaGone.object! exPlainsId).zone == .exile &&
    !gSagaGone.battlefield.any (·.name == plains.name)

  -- 2b. Departed-source LKI: `returnLinkedExileToHand (some sagaSrcId)` & Currency Converter `.currencyReturn` find exiled cards after source departed!
  let gHandAfterDepart : Game := gSagaGone.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaSrcId)
  let gCur0 : Game := addPermanent (insertObject miniAfterDraw plains me (.graveyard me)) { name := "Phase20 Currency Box", types := #[.artifact] } me me
  let curSrcId := (gCur0.battlefield.filter (·.name == "Phase20 Currency Box"))[0]!.id
  let gyPlainsId := (gCur0.player me).graveyard.back!
  let gCur1 : Game := gCur0.exileSearchedLinkedLoop me #[gyPlainsId] (some curSrcId) (cause := some testCause)
  let curExId := (gCur1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let (gCurDeparted, _) := gCur1.move curSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gCurResolved : Game :=
    gCurDeparted.withResolvingContext (some curSrcId) me fun g =>
      g.applyAbilityEffect me currencyConverter.activatedAbilities[1]!.effect #[] (some curSrcId)
  let departedSagaAndCurrencyOk : Bool :=
    (gHandAfterDepart.player me).hand.any (fun id => (gHandAfterDepart.object! id).name == plains.name) &&
    !(gCurResolved.objects.any (fun o => o.id == curExId && o.zone == .exile)) &&
    gCurResolved.battlefield.any (fun o => gCurResolved.hasSubtype o .treasure)

  -- 2c. `onLeaveReturnExiled` reconstructs `leaveTriggerExile` via LKI when `sourceId` has already moved to `.graveyard`!
  let gFh0 : Game := addPermanent (addPermanent miniAfterDraw { bear with name := "Phase20 Hunter" } me me) hero opp20 opp20
  let hunterId := (gFh0.battlefield.filter (·.name == "Phase20 Hunter"))[0]!.id
  let huntedObj := (gFh0.battlefield.filter (·.name == hero.name))[0]!
  let gFh1 : Game := gFh0.exileSearchedLinkedLoop me #[huntedObj.id] (some hunterId) (cause := some testCause)
  let (gFhDead, _) := gFh1.move hunterId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gFhReturned : Game :=
    gFhDead.withResolvingContext (some hunterId) me fun g =>
      g.applyTriggeredAbility me .onLeaveReturnExiled (some hunterId)
  let departedHunterLkiOk : Bool :=
    !gFhDead.battlefield.any (·.name == hero.name) &&
    gFhReturned.battlefield.any (fun o => o.name == hero.name && o.controller == some opp20)

  mustHold "2a.leaveTriggerVsLinkedOk" leaveTriggerVsLinkedOk &&
  mustHold "2b.departedSagaAndCurrencyOk" departedSagaAndCurrencyOk &&
  mustHold "2c.departedHunterLkiOk" departedHunterLkiOk &&
  mustHold "2.replay" ([gEx1, gSagaGone, gHandAfterDepart, gCur1, gCurDeparted, gCurResolved, gFh1, gFhDead, gFhReturned].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. `finishConcedePriority` `hasWaitingTriggers` & active-prompt preservation across `concede`,
--    `afterWardResolved` post-ward continuation chaining, and CR 122.1c SBA shield-counter destruction & CR 800.4a departure guards.
#guard
  -- 3a. Active prompt (`Pending.scry`) on `⟨0⟩` is preserved when `⟨1⟩` concedes in 3-player game,
  --     and a `WaitingTrigger` queued on `⟨0⟩` when `⟨2⟩` concedes is flushed onto `g.stack` by `finishConcedePriority`!
  let g3p0 : Game := mkThreePlayer20 301
  let g3pScry : Game := g3p0.beginScry ⟨0⟩ 1
  let g3pAfterConcedePrompt : Game := g3pScry.concede ⟨1⟩
  let promptPreservedOk : Bool :=
    match g3pAfterConcedePrompt.pending with
    | .scry p _ _ => p == ⟨0⟩
    | _ => false
  let diesWatcher : CardDef := {
    bear with
    name := "Phase20 Dies Watcher"
    triggeredAbilities := #[.onEnterDraw 1]
  }
  let g3pTrig0 : Game := addPermanent (addPermanent (mkThreePlayer20 302) diesWatcher ⟨0⟩ ⟨0⟩) bear ⟨0⟩ ⟨2⟩
  -- Give `⟨2⟩` priority and queue a waiting trigger before `⟨2⟩` concedes so `finishConcedePriority` sees `hasWaitingTriggers`:
  let watcherObj := (g3pTrig0.battlefield.filter (·.name == "Phase20 Dies Watcher"))[0]!
  let wtConcede : WaitingTrigger := {
    controller := ⟨0⟩
    source := watcherObj
    ability := .onEnterDraw 1
    pattern := .thisLeaves
    checked := true
    eventCause := testCause
  }
  let g3pTrig1 : Game := (g3pTrig0.change (.priority ⟨2⟩)).recordReflexiveTrigger wtConcede
  let g3pTrigConceded : Game := g3pTrig1.concede ⟨2⟩
  let concedeFlushedTriggersOk : Bool :=
    !g3pTrigConceded.hasWaitingTriggers &&
    g3pTrigConceded.stack.size == 1

  -- 3b. `afterWardResolved` / `finishWardAndDrain`: declining `.payWard` drains an outer `pendingReplacement` continuation!
  let wardTargetDef : CardDef := { bear with name := "Phase20 Ward Host", keywords := #[.ward (CostSpec.ofGeneric 2)] }
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw { lightningBolt with manaCost := ManaCost.empty } me (.hand me)) wardTargetDef opp20 opp20
  let wdHostId := (gWd0.battlefield.filter (·.name == "Phase20 Ward Host"))[0]!.id
  let wdBoltId := (gWd0.player me).hand.back!
  let gWdCast : Game := mustApply (mustApply gWd0 me (.cast wdBoltId)) me (.target (Target.permanent wdHostId))
  let wdTrigEntry := gWdCast.stack.back!
  let gWdPrompt0 : Game := gWdCast.resolveTop
  -- Push a post-ward log continuation into `outerPendingReplacements` and verify declining ward drains it!
  let gWdPrompt : Game := gWdPrompt0.change (.pushTask (.work (.logMessage "Phase20 post-ward continuation ran")))
  let gWdDeclined : Game := mustApply gWdPrompt me .decline
  let wardContinuationOk : Bool :=
    (gWdCast.object! wdTrigEntry.objectId).triggeredAbility.isSome &&
    gWdDeclined.pending == .none &&
    gWdDeclined.tasks.isEmpty &&
    gWdDeclined.log.any (·.contains "Phase20 post-ward continuation ran")

  -- 3c. CR 122.1c SBA shield-counter destruction & CR 800.4a damage/life departure guards!
  let gSh0 : Game := addPermanent miniAfterDraw bear me me
  let shBearId := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let gSh1 : Game :=
    (gSh0.recordPutCounters shBearId .shield 1 (some me) (cause := some testCause)).record
      (GameEvent.damageMarked gSh0.turnNumber shBearId 2 (cause := testCause))
  let preSbaIdx := gSh1.events.size
  let gShAfterSba : Game := gSh1.checkSBA
  let sbaSlice := gShAfterSba.events.extract preSbaIdx gShAfterSba.events.size
  let shieldRemovedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .shield (.removed 1) _)) => true
    | _ => false
  let destroyedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) .destroy _ _ _)) => before.id == some shBearId
    | _ => false
  -- Departure guards on `gainLife`, `loseLife`, `setLife`, `dealDamageToPlayer`:
  let gDep0 : Game := (mkThreePlayer20 303).concede ⟨2⟩
  let preDepEvs := gDep0.events.size
  let gDepAfter : Game :=
    (((gDep0.gainLife ⟨2⟩ 5 (cause := some testCause)).loseLife ⟨2⟩ 3 (cause := some testCause)).setLife
      ⟨2⟩ 10 "set departed" (cause := some testCause)).dealDamageToPlayer ⟨2⟩ 4 (cause := some testCause)
  let sbaShieldAndDepartedLifeOk : Bool :=
    (match shieldRemovedIdx?, destroyedIdx? with | some si, some di => si < di | _, _ => false) &&
    gShAfterSba.log.any (·.contains "A shield counter is removed") &&
    gDepAfter.events.size == preDepEvs

  mustHold "3a.promptPreservedOk" promptPreservedOk &&
  mustHold "3a.concedeFlushedTriggersOk" concedeFlushedTriggersOk &&
  mustHold "3b.wardContinuationOk" wardContinuationOk &&
  mustHold "3c.sbaShieldAndDepartedLifeOk" sbaShieldAndDepartedLifeOk &&
  mustHold "3.replay" ([g3pAfterConcedePrompt, g3pTrigConceded, gWdDeclined, gShAfterSba, gDepAfter].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 601.2b,f,g pre-stack zone cost calculation (`announceX`), `payLife > 0` mana-ability window,
--    `Casting.canCast` (`payLifeEqualManaValue` & `cosmicAwarenessFlash`), and `forObject` provenance.
#guard
  -- 4a. Casting an `{X}{R}` spell from `.exile` while controlling `costReductionNotFromHand := 2`:
  --     `announceX` with `X = 2` evaluates `applyCastCostReductions` against `prop.original.zone == .exile` so `{2}{R}` reduces to `{R}`!
  let reducerDef : CardDef := { bear with name := "Phase20 Exile Reducer", staticAbilities := #[.costReductionNotFromHand 2] }
  let xBurnDef : CardDef := {
    name := "Phase20 X Burn"
    manaCost := { symbols := #[.x, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gExX0 : Game :=
    (addPermanent (insertObject miniAfterDraw xBurnDef me .exile) reducerDef me me).addMana
      me (.colored .red) 1 (cause := some testCause)
  let exBurnId := (gExX0.objects.filter (fun o => o.name == "Phase20 X Burn" && o.zone == .exile))[0]!.id
  let gExX1 : Game := gExX0.createEffect (.playPermission exBurnId { player := me } 1) (cause := some testCause)
  let gExXCast : Game := mustApply gExX1 me (.cast exBurnId)
  let gExXChosen : Game := mustApply gExXCast me (.chooseX 2)
  let gExXPaid : Game := mustApply gExXChosen me .pay
  let preStackZoneCostOk : Bool :=
    gExXPaid.pending == .none &&
    gExXPaid.stack.size == 1 &&
    (gExXPaid.object! gExXPaid.stack.back!.objectId).chosenX == some 2

  -- 4b. `payLifeEqualManaValue` (`canCast` respects `lifeLocked` / `life < mv`; targeted cast opens `.activateManaAbilities` window and records `forObject`)
  --     & `cosmicAwarenessFlash` checks departed opponents while excluding 2HG teammates!
  let twoMvPingDef : CardDef := {
    lightningBolt with
    name := "Phase20 TwoMV Ping"
    manaCost := ManaCost.ofGeneric 2
  }
  let gLifeCast0 : Game := insertObject miniAfterDraw twoMvPingDef me .exile
  let lifePingId := (gLifeCast0.objects.filter (fun o => o.name == "Phase20 TwoMV Ping" && o.zone == .exile))[0]!.id
  let gLifeCast1 : Game := gLifeCast0.createEffect (.playPermission lifePingId { player := me, payLifeEqualManaValue := true } 1) (cause := some testCause)
  let gLifeLocked : Game := gLifeCast1.createEffect (.lifeCantChange me) (cause := some testCause)
  let gLifeTarget : Game := mustApply (mustApply gLifeCast1 me (.cast lifePingId)) me (.target (Target.player opp20))
  let openedPayWindow := gLifeTarget.pending == .activateManaAbilities me
  let stackedPingId := gLifeTarget.proposedSpell.map (·.spellId) |>.getD ⟨0⟩
  let gLifePaid : Game := mustApply gLifeTarget me .pay
  let lifeCostHasForObj := gLifePaid.events.any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false false)), some (.costPayment .life q (some oid)) =>
      p == me && q == me && oid == stackedPingId
    | _, _ => false
  -- `cosmicAwarenessFlash`:
  let flashGrantDef : CardDef := {
    name := "Phase20 Cosmic Grant"
    types := #[.enchantment]
    staticAbilities := #[StaticAbility.flashIfOpponentCastThisTurn]
  }
  let gFlash2hg0 : Game := addPermanent mkTwoHeadedGiant20 flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash2hgMateCast : Game :=
    let g := insertObject gFlash2hg0 { lightningBolt with manaCost := ManaCost.empty } ⟨1⟩ (.hand ⟨1⟩)
    let cid := (g.player ⟨1⟩).hand.back!
    mustApply (mustApply (g.change (.priority ⟨1⟩)) ⟨1⟩ (.cast cid)) ⟨1⟩ (.target (Target.player ⟨2⟩))
  let gFlash3p0 : Game := addPermanent (mkThreePlayer20 402) flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash3pOppCast : Game :=
    let g := insertObject gFlash3p0 { lightningBolt with manaCost := ManaCost.empty } ⟨2⟩ (.hand ⟨2⟩)
    let cid := (g.player ⟨2⟩).hand.back!
    (mustApply (mustApply (g.change (.priority ⟨2⟩)) ⟨2⟩ (.cast cid)) ⟨2⟩ (.target (Target.player ⟨1⟩))).concede ⟨2⟩
  let lifeCastAndFlashOk : Bool :=
    gLifeCast1.canCast me (gLifeCast1.object! lifePingId) &&
    !gLifeLocked.canCast me (gLifeLocked.object! lifePingId) &&
    openedPayWindow &&
    lifeCostHasForObj &&
    !gFlash2hgMateCast.cosmicAwarenessFlash ⟨0⟩ &&
    gFlash3pOppCast.cosmicAwarenessFlash ⟨0⟩

  -- 4c. Optional mana payment in `ResolutionChoices` (`chooseBool` with mana cost) threads `forObject := some srcId`!
  let gMayPay0 : Game :=
    (addPermanent miniAfterDraw hero me me).addMana me (.colored .red) 1 (cause := some testCause)
  let mpHeroId := (gMayPay0.battlefield.filter (·.name == hero.name))[0]!.id
  let preMpEvs := gMayPay0.events.size
  let gMayPayDone : Game :=
    gMayPay0.withResolvingContext (some mpHeroId) me fun g =>
      let gPrompt := (g.chainTask (.interp {
        ctx := { controller := me, sourceId := some mpHeroId }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 1) .noop] })).change
        (.pending (.resolutionChoice me (.chooseBool "may pay {R}"
          (cost? := some (CostSpec.ofMana ⟨#[.colored .red]⟩))
          (sourceId := some mpHeroId))))
      match gPrompt.answerResolutionChoice me .accept with
      | .ok g' => g'
      | .error e => panic! e
  let manaSpentForObjOk := (gMayPayDone.events.extract preMpEvs gMayPayDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent p _ (some oid))), some (.costPayment .mana q (some oid2)) =>
      p == me && q == me && oid == mpHeroId && oid2 == mpHeroId
    | _, _ => false

  mustHold "4a.preStackZoneCostOk" preStackZoneCostOk &&
  mustHold "4b.lifeCastAndFlashOk" lifeCastAndFlashOk &&
  mustHold "4c.manaSpentForObjOk" manaSpentForObjOk &&
  mustHold "4.replay" ([gExXPaid, gLifeLocked, gLifeTarget, gLifePaid, gFlash2hgMateCast, gFlash3pOppCast, gMayPayDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. Modal `.activatedAbility` `CastEvent.announced`, non-ability modal spell `resolvingModes` cleanup,
--    and `!wt.checked` multi-copy (`prowessTriggers`) `TriggerQueueEvent.triggered`.
#guard
  -- 5a. Modal activated ability emits exactly one `CastEvent.announced` with `modes := #[1]` and respects `sourceId` protection in `modeIsChoosable`!
  let modalActDef : CardDef := {
    name := "Phase20 Modal Rod"
    manaCost := ManaCost.ofColor .red
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      {
        targets := .creature
        body := Instruction.tap (.target 0)
      },
      {
        body := Instruction.drawFixed 1
      }
    ]]
  }
  let protRedBear : CardDef := {
    bear with
    name := "Phase20 ProtRed Bear"
    keywords := #[.protection (.color (.literal .red))]
  }
  -- Only creature on battlefield has protection from red, so Mode 0 is unchoosable for `modalActDef` (`sourceId`), while Mode 1 is choosable!
  let gModAct0 : Game := addPermanent (addPermanent miniAfterDraw modalActDef me me) protRedBear opp20 opp20
  let rodId := (gModAct0.battlefield.filter (·.name == "Phase20 Modal Rod"))[0]!.id
  let preActIdx := gModAct0.events.size
  let gModAct1 : Game := mustApply gModAct0 me (.activate rodId 0)
  let mode0Rejected := !(gModAct1.apply me (.chooseMode 0)).isOk
  let gModActChosen : Game := mustApply gModAct1 me (.chooseMode 1)
  let actAnnouncedModes := (gModActChosen.events.extract preActIdx gModActChosen.events.size).filterMap fun e =>
    match e.change with
    | .rules (.cast (.announced _ ms _ _)) => some ms
    | _ => none
  let modalActivatedOk : Bool :=
    mode0Rejected &&
    actAnnouncedModes == #[#[1]] &&
    gModActChosen.stack.size == 1

  -- 5b. Non-ability modal spell clears `g.resolvingModes` after resolution!
  let modalSorcery20 : CardDef := {
    name := "Phase20 Modal Sorcery"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := { body := .chooseModes { modes := #[
        { body := Instruction.drawFixed 1 },
        { body := Instruction.gainLifeFixed 2 }
      ] } }
    }
  }
  let gModSp0 : Game := insertObject miniAfterDraw modalSorcery20 me (.hand me)
  let modSpId := (gModSp0.player me).hand.back!
  let gModSpStacked : Game := mustApply (mustApply gModSp0 me (.cast modSpId)) me (.chooseMode 0)
  let gModSpResolved : Game := gModSpStacked.resolveTop
  let resolvingModesClearedOk : Bool :=
    gModSpResolved.resolvingModes.isNone &&
    gModSpResolved.stack.isEmpty

  -- 5c. Double prowess (`prowessInstances := 2`) emits 2 `TriggerQueueEvent.triggered` events!
  let dblProwessDef : CardDef := {
    (creature "Phase20 Twin Monk" ManaCost.empty #[.monk] 1 2 (keywords := #[Keyword.prowess])) with
    keywords := #[Keyword.prowess, Keyword.prowess]
  }
  let gProw0 : Game := addPermanent (insertObject miniAfterDraw modalSorcery20 me (.hand me)) dblProwessDef me me
  let monkId := (gProw0.battlefield.filter (·.name == "Phase20 Twin Monk"))[0]!.id
  let prowSpId := (gProw0.player me).hand.back!
  let preProwIdx := gProw0.events.size
  let gProwCast : Game := mustApply (mustApply gProw0 me (.cast prowSpId)) me (.chooseMode 1)
  let prowTriggeredCount := (gProwCast.events.extract preProwIdx gProwCast.events.size).filter (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered s _ _ _)) => s.id == some monkId
    | _ => false) |>.size
  let doubleProwessTriggeredOk : Bool := prowTriggeredCount == 2

  mustHold "5a.modalActivatedOk" modalActivatedOk &&
  mustHold "5b.resolvingModesClearedOk" resolvingModesClearedOk &&
  mustHold "5c.doubleProwessTriggeredOk" doubleProwessTriggeredOk &&
  mustHold "5.replay" ([gModActChosen, gModSpStacked, gModSpResolved, gProwCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 707.10c `.copySourceSpellXTimes`, `.damageUpToOneAndPlayer` skipped-slot indexing,
--    `Targeting.spellPaidTeamwork` isolation, and CR 701.14b fight/target legality.
#guard
  -- 6a. `copyThisSpellXTimesThenDamage` cast with `X = 2` creates 2 stack copies and offers `.newTargetsForCopies` for both!
  let pbbDef20 : CardDef := {
    name := "Phase20 Barrage"
    manaCost := { symbols := #[.x, .colored .red, .colored .red] }
    types := #[.sorcery]
    triggeredAbilities := #[.onCastCopyThisSpellXTimes]
    spellAbility := some { effect := Effect.dealDamageToCreature 1 }
  }
  let gPbb0 : Game :=
    (addPermanent (addPermanent (insertObject miniAfterDraw pbbDef20 me (.hand me)) bear opp20 opp20) hero opp20 opp20).addMana
      me (.colored .red) 4 (cause := some testCause)
  let pbbHandId := (gPbb0.player me).hand.back!
  let oppBearId := (gPbb0.battlefield.filter (fun o => o.name == bear.name && gPbb0.controlledBy o opp20))[0]!.id
  let oppHeroId := (gPbb0.battlefield.filter (fun o => o.name == hero.name && gPbb0.controlledBy o opp20))[0]!.id
  let gPbbCast : Game :=
    mustApply (mustApply (mustApply (mustApply gPbb0 me (.cast pbbHandId)) me (.chooseX 2)) me (.target (Target.permanent oppBearId))) me .pay
  let gPbbTrigRes : Game := gPbbCast.resolveTop
  let gPbbRetargeted : Game :=
    mustApply (mustApply gPbbTrigRes me (.choosePermanents #[oppHeroId])) me .decline
  let copyXTimesOk : Bool :=
    (match gPbbTrigRes.pending with
     | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 2
     | _ => false) &&
    gPbbRetargeted.pending == .none &&
    gPbbRetargeted.stack.size == 3

  -- 6b. Up-to-one + player damage with slot `0` skipped (`resolvingSkippedSlots := #[0]`) deals 2 damage to `opp20`!
  let upToOneAndPlEff : Effect := {
    targets := (.ofSlots #[
      { domain := .creatureOrPlaneswalker, count := .upTo 1 },
      .of .anyPlayer
    ])
    body := Instruction.dealDamageFixed (.both (.target 0) (.target 1)) 2
  }
  let gSkip0 : Game := addPermanent miniAfterDraw bear me me
  let skipSrcId := (gSkip0.battlefield.filter (·.name == bear.name))[0]!.id
  let oppPreLife := (gSkip0.player opp20).life
  let gSkip1 : Game :=
    gSkip0.withResolvingContext (some skipSrcId) me fun g =>
      (g.change (.resolvingSkippedSlots #[0])).applyAbilityEffect
        me upToOneAndPlEff #[Target.player opp20] (some skipSrcId)
  let skippedSlotDamageOk : Bool := (gSkip1.player opp20).life == oppPreLife - 2

  -- 6c. `Targeting.spellPaidTeamwork` returns `false` when an unrelated teamwork spell sits on `g.stack`, and `true` when retargeting a teamwork copy!
  let gTw0 : Game := insertObject miniAfterDraw bear me .stack (some me)
  let twSpId := (gTw0.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
  let gTw1 : Game :=
    (gTw0.putStackEntry me twSpId).record
      (GameEvent.announced gTw0.turnNumber twSpId (costs := #[.teamwork #[⟨10⟩, ⟨11⟩]]))
  let gTwCopyPrompt : Game := gTw1.change (.pending (.resolutionChoice me (.retargetStackObjects #[twSpId])))
  let teamworkIsolationOk : Bool :=
    !gTw1.spellPaidTeamwork &&
    gTwCopyPrompt.spellPaidTeamwork

  -- 6d. CR 701.14b fight legality: non-creature artifact or hexproof opponent creature cannot fight!
  let nonCreatureArt : CardDef := { name := "Phase20 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let hexOppDef : CardDef := { bear with name := "Phase20 Hex Fighter", keywords := #[Keyword.hexproof] }
  let gFg0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) nonCreatureArt opp20 opp20) hexOppDef opp20 opp20
  let myFighterId := (gFg0.battlefield.filter (fun o => o.name == bear.name && gFg0.controlledBy o me))[0]!.id
  let relicId := (gFg0.battlefield.filter (·.name == "Phase20 Relic"))[0]!.id
  let hexFighterId := (gFg0.battlefield.filter (·.name == "Phase20 Hex Fighter"))[0]!.id
  let fightEff : Effect := { targets := .creature, body := .damage (.fight .this (.target 0)) }
  let gFgRelic : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent relicId] (some myFighterId)
  let gFgHex : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent hexFighterId] (some myFighterId)
  let fightLegalityOk : Bool :=
    (gFgRelic.object! myFighterId).status.damage == 0 &&
    gFgRelic.log.back? == some "The target is no longer legal" &&
    (gFgHex.object! myFighterId).status.damage == 0 &&
    gFgHex.log.back? == some "The target is no longer legal"

  mustHold "6a.copyXTimesOk" copyXTimesOk &&
  mustHold "6b.skippedSlotDamageOk" skippedSlotDamageOk &&
  mustHold "6c.teamworkIsolationOk" teamworkIsolationOk &&
  mustHold "6d.fightLegalityOk" fightLegalityOk &&
  mustHold "6.replay" ([gPbbCast, gPbbTrigRes, gPbbRetargeted, gSkip1, gTw1, gTwCopyPrompt, gFgRelic, gFgHex].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 508.8 combat-phase bound, empty-assigner `beginCombatDamageAssignment`,
--    player-only `attackTaxPerCreature`, `Agent.choose` `mustAttackIfAble`, and CR 506.5 / 810.7f `attackingAlone`.
namespace Part3G43

-- 7a. CR 508.8: token created attacking in `.beginningOfCombat` advances into `.declareBlockers` even when `declareAttackers #[]` declares 0;
--     and an extra `.combat` phase after a prior combat with attackers skips `.declareBlockers` when 0 attack in the extra combat!
private def gBoc0 : Game := miniAfterDraw.beginStep .beginningOfCombat

private def _h1 := gBoc0.createOneToken me bear (attacking := true) (cause := some testCause)
private def gBoc1 := _h1.1
private def bocTok := _h1.2

private def gBocExiled : Game := (gBoc1.move bocTok.id .exile none (cause := some testCause)).1

private def gBocDecl : Game := mustApply (mustApply gBocExiled me .pass) opp20 .pass

private def gBocZeroDecl : Game := mustApply gBocDecl me (.declareAttackers #[] none #[] #[])

private def gBocAfterDecl : Game := mustApply (mustApply gBocZeroDecl me .pass) opp20 .pass

-- Extra combat phase after a combat where `skBear` attacked (and was exiled before extra combat):
private def gExCb0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def exCbAtk := (gExCb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gExCb1 : Game := mustApply (mustApply (gExCb0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gExCb2 : Game := mustApply gExCb1 me (.declareAttackers #[exCbAtk] none #[] #[])

private def gExCb3 : Game := ((gExCb2.move exCbAtk .exile none (cause := some testCause)).1).record
  (GameEvent.extraPhaseAdded gExCb2.turnNumber .combat .current (cause := testCause))

-- Advance out of first combat into postcombat / extra combat `.declareAttackers`:
private def gExCbBlk : Game := mustApply (mustApply gExCb3 me .pass) opp20 .pass

private def gExCbDmg : Game := mustApply (mustApply gExCbBlk me .pass) opp20 .pass

private def gExCbEoc : Game := mustApply (mustApply gExCbDmg me .pass) opp20 .pass

private def gExCb2Boc : Game := mustApply (mustApply gExCbEoc me .pass) opp20 .pass

private def gExCb2Decl : Game := mustApply (mustApply gExCb2Boc me .pass) opp20 .pass

private def gExCb2Zero : Game := mustApply gExCb2Decl me (.declareAttackers #[] none #[] #[])

private def gExCb2After : Game := mustApply (mustApply gExCb2Zero me .pass) opp20 .pass

-- 7b. First-strike attacker (with no regular-damage assigners) deals damage in FS step and regular `.combatDamage` step grants priority without prompting!
private def fsHeroDef : CardDef := { bear with name := "Phase20 FS Hero", keywords := #[Keyword.firstStrike, Keyword.haste] }

private def gFs0 : Game := addPermanent miniAfterDraw fsHeroDef me me

private def fsId := (gFs0.battlefield.filter (·.name == "Phase20 FS Hero"))[0]!.id

private def gFs1 : Game := mustApply (mustApply (gFs0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gFs2 : Game := mustApply gFs1 me (.declareAttackers #[fsId] none #[] #[])

private def gFsBlk : Game := mustApply (mustApply gFs2 me .pass) opp20 .pass

private def gFsBlkDone : Game := mustApply gFsBlk opp20 (.declareBlockers #[])

private def gFsDmg1 : Game := mustApply (mustApply gFsBlkDone me .pass) opp20 .pass

private def gFsDmg2 : Game := mustApply (mustApply gFsDmg1 me .pass) opp20 .pass

-- 7c. Player-only `attackTaxPerCreature` (attacking planeswalker is untaxed) & `Agent.choose` prioritizes `mustAttackIfAble`!
private def taxEnchDef : CardDef := {
  name := "Phase20 Tax Ench"
  types := #[.enchantment]
  staticAbilities := #[.creaturesCantAttackYouUnlessPayIfEnduringStory 2]
}

private def pwDef20 : CardDef := {
  name := "Phase20 Target PW"
  types := #[.planeswalker]
  loyalty := some 3
}

private def mustBearDef : CardDef := {
  bear with
  name := "Phase20 Must Bear"
  keywords := #[Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gTax0__s32 : Game :=
  (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me) mustBearDef me me) taxEnchDef opp20 opp20) pwDef20 opp20 opp20).record
    (GameEvent.gainedDesignation miniAfterDraw.turnNumber opp20 .enduringStory (cause := some testCause))

private def optAtkId := (gTax0__s32.battlefield.filter (fun o => o.name == bear.name && gTax0__s32.controlledBy o me))[0]!.id

private def mustAtkId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Must Bear"))[0]!.id

private def oppPwId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Target PW"))[0]!.id

private def gTax0 : Game := gTax0__s32.recordPutCounters oppPwId .loyalty 3 (some opp20) (cause := some testCause)

private def gTaxDecl : Game := mustApply (mustApply (gTax0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gPwUntaxed : Game := mustApply gTaxDecl me (.declareAttackers #[optAtkId, mustAtkId] (some opp20) #[] #[some oppPwId, some oppPwId])

-- With Tomik (`planeswalkersAttackedByOneAtMost`) limiting `oppPwId` to 1 attacker and 0 mana in pool,
-- `Agent.choose` prioritizes `mustAtkId` (which `mustAttackIfAble`) over `optAtkId`!
private def tomikDef : CardDef := { bear with name := "Phase20 Tomik", staticAbilities := #[.planeswalkersAttackedByOneAtMost] }

private def gTomikDecl : Game := addPermanent gTaxDecl tomikDef opp20 opp20

-- 7d. CR 506.5 / 810.7f `attackingAlone`: in 2HG, when both `⟨0⟩` and teammate `⟨1⟩` control 1 attacking creature, neither attacks alone!
private def gAlone0 : Game := addPermanent (addPermanent mkTwoHeadedGiant20 { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) { hero with keywords := #[Keyword.haste] } ⟨1⟩ ⟨1⟩

private def a0 := (gAlone0.battlefield.filter (·.name == bear.name))[0]!.id

private def a1 := (gAlone0.battlefield.filter (·.name == hero.name))[0]!.id

private def gAloneOne : Game := gAlone0.markAttacking a0 (cause := some testCause)

private def gAloneBoth : Game := gAloneOne.markAttacking a1 (cause := some testCause)

#guard
  let combatPhaseBoundOk : Bool :=
    gBocAfterDecl.step == .declareBlockers &&
    gExCb2Boc.step.phase == .combat &&
    gExCb2Boc.step == .beginningOfCombat &&
    gExCb2After.step == .endOfCombat
  let fsEmptySecondStepOk : Bool :=
    gFsDmg1.step == .combatDamage &&
    gFsDmg1.pending == .none &&
    (gFsDmg1.player opp20).life == (gFs0.player opp20).life - 2 &&
    gFsDmg2.step == .combatDamage &&
    gFsDmg2.pending == .none &&
    (gFsDmg2.player opp20).life == (gFs0.player opp20).life - 2
  mustHold "7a.combatPhaseBoundOk" combatPhaseBoundOk &&
  mustHold "7b.fsEmptySecondStepOk" fsEmptySecondStepOk

#guard
  -- With 0 mana: attacking `opp20` directly fails, while attacking `oppPwId` with both creatures succeeds without paying tax!
  let directPlayerTaxed := !(gTaxDecl.apply me (.declareAttackers #[mustAtkId] (some opp20) #[] #[none])).isOk
  let agentPickedMust : Bool :=
    match Agent.choose gTomikDecl me with
    | some act =>
      match gTomikDecl.apply me act with
      | .ok gAfter => (gAfter.object! mustAtkId).status.attacking && !(gAfter.object! optAtkId).status.attacking
      | .error _ => false
    | none => false
  let taxAndAgentOk : Bool :=
    gTaxDecl.attackTaxPerCreature opp20 == 2 &&
    directPlayerTaxed &&
    (gPwUntaxed.object! mustAtkId).status.attackingPlaneswalker? == some oppPwId &&
    agentPickedMust
  let gDeclOne : Game :=
    match (gAlone0.beginStep .declareAttackers).declareAttackers ⟨0⟩ #[a0] with
    | .ok g => g
    | .error e => panic! e
  let isAlone (g : Game) (ctrl : PlayerId) (id : ObjectId) : Bool :=
    EvalExpr.evalObjectPred g { controller := ctrl } (.live (g.object! id)) (.combatRole .attackingAlone)
  let attackingAlone2hgOk : Bool :=
    isAlone gAloneOne ⟨0⟩ a0 &&
    isAlone gDeclOne ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨1⟩ a1
  mustHold "7c.taxAndAgentOk" taxAndAgentOk &&
  mustHold "7d.attackingAlone2hgOk" attackingAlone2hgOk

#guard
  mustHold "7.replay" ([gBocAfterDecl, gExCb2After, gFsDmg1, gFsDmg2, gPwUntaxed, gTomikDecl, gAloneOne, gAloneBoth].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G43

-- 8. CR 810 Two-Headed Giant win/loss/teammate & CR 800.4i departed-opponent queries,
--    CR 724.1 / 810.5 `playerControl` & self-control limits, and batched `createEffects` / multi-effect helpers.
#guard
  -- 8a. CR 810 Two-Headed Giant:
  --     - Opponent's `opponentsCantWin := true` blocks `.winTheGame` on `⟨0⟩`'s team;
  --     - Teammate's `.opponentsCantCastOnYourTurn` allows teammate `⟨1⟩` to cast while blocking opponent `⟨2⟩`;
  --     - `corruptedToxicLifelink` ignores teammate poison (`>= 3`) and activates on opponent poison (`>= 3`);
  --     - Departed opponent's `loggedNoncombatDamage` still grants `.flyingHasteIfOpponentDealtNoncombat` (CR 800.4i)!
  let cantWinDef : CardDef := { bear with name := "Phase20 NoWin Angel", staticAbilities := #[.cantLoseAndOpponentsCantWin] }
  let abolisherDef : CardDef := { bear with name := "Phase20 Teammate Abolisher", staticAbilities := #[.opponentsCantCastOnYourTurn] }
  let corruptedDef : CardDef := { bear with name := "Phase20 Corrupted Bear", keywords := #[.toxic 1], staticAbilities := #[.corruptedToxicLifelink] }
  let freeInstant20 : CardDef := { name := "Phase20 Free Opt", manaCost := ManaCost.empty, types := #[.instant], spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }}
  let g2hWin0 : Game := addPermanent (addPermanent (addPermanent mkTwoHeadedGiant20 cantWinDef ⟨2⟩ ⟨2⟩) abolisherDef ⟨0⟩ ⟨0⟩) corruptedDef ⟨0⟩ ⟨0⟩
  let corId := (g2hWin0.battlefield.filter (·.name == "Phase20 Corrupted Bear"))[0]!.id
  let g2hTryWin : Game :=
    g2hWin0.withResolvingContext none ⟨0⟩ fun g =>
      g.applyTriggeredAbility ⟨0⟩ (TriggeredAbility.mkTrigger .thisEnters { body := .player (.setStatus .you .winGame) }) none
  let g2hMateSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨1⟩ (.hand ⟨1⟩)).change (.priority ⟨1⟩)
  let mateSpId := (g2hMateSpell0.player ⟨1⟩).hand.back!
  let g2hMateCastOk : Game := mustApply g2hMateSpell0 ⟨1⟩ (.cast mateSpId)
  let g2hOppSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)
  let oppSpId := (g2hOppSpell0.player ⟨2⟩).hand.back!
  let oppCastBlocked := !(g2hOppSpell0.apply ⟨2⟩ (.cast oppSpId)).isOk
  let g2hMatePoison : Game := g2hWin0.record (GameEvent.poisoned g2hWin0.turnNumber ⟨1⟩ 3 (cause := testCause))
  let g2hOppPoison : Game := g2hMatePoison.record (GameEvent.poisoned g2hMatePoison.turnNumber ⟨2⟩ 3 (cause := testCause))
  -- CR 800.4i departed-opponent `loggedNoncombatDamage`:
  let noncombatFlierDef : CardDef := {
    bear with
    name := "Phase20 Noncombat Flier"
    staticAbilities := #[.flyingHasteIfOpponentDealtNoncombat]
  }
  let gDepDmg0 : Game := addPermanent (mkThreePlayer20 801) noncombatFlierDef ⟨0⟩ ⟨0⟩
  let flierId := (gDepDmg0.battlefield.filter (·.name == "Phase20 Noncombat Flier"))[0]!.id
  let gDepDmg1 : Game := (gDepDmg0.dealDamageToPlayer ⟨2⟩ 1 (cause := some testCause)).concede ⟨2⟩
  let twoHeadedAndDepartedOk : Bool :=
    !g2hTryWin.over &&
    g2hMateCastOk.stack.size == 1 &&
    oppCastBlocked &&
    !g2hMatePoison.hasLifelink (g2hMatePoison.object! corId) &&
    g2hOppPoison.hasLifelink (g2hOppPoison.object! corId) &&
    gDepDmg1.hasFlying (gDepDmg1.object! flierId) &&
    gDepDmg1.hasHaste (gDepDmg1.object! flierId)

  -- 8b. CR 724.1 / 805.4 / 810.2,5 2HG shared-turn `playerControl` expiry, departed-teammate skip,
  --     extra-turn single-turn expiry, & self-control limits (`canChooseOutsideGame`, `canMakeTournamentDecision`)!
  let g2hCtrl0 : Game := mkTwoHeadedGiant20 802
  let g2hCtrl1 : Game :=
    g2hCtrl0.withResolvingContext none ⟨0⟩ fun g =>
      g.setPlayerControl ⟨0⟩ ⟨3⟩ (onNextTurn := true)
  -- `startNextTurnAndBegin` advances `⟨0⟩ -> ⟨1⟩` (still team 0/1), `⟨1⟩ -> ⟨2⟩` (teammate of `⟨3⟩`),
  -- `⟨2⟩ -> ⟨3⟩` (`⟨3⟩`'s own half of that shared turn), and `⟨3⟩ -> ⟨0⟩` (next opposing turn):
  let g2hCtrlMateTurn : Game := g2hCtrl1.startNextTurnAndBegin
  let g2hCtrlTeamSeat1 : Game := g2hCtrlMateTurn.startNextTurnAndBegin
  let g2hCtrlTeamSeat2 : Game := g2hCtrlTeamSeat1.startNextTurnAndBegin
  let g2hCtrlAfterTeamTurn : Game := g2hCtrlTeamSeat2.startNextTurnAndBegin
  -- Skipping a departed teammate `⟨2⟩` keeps `onNextTurn` control of still-living `⟨3⟩` for `⟨3⟩`'s turn:
  let g2hDepMate0 : Game := g2hCtrl1.playerLeavesGame ⟨2⟩
  let g2hDepMateTurn1 : Game := g2hDepMate0.startNextTurnAndBegin
  let g2hDepMateTargetTurn : Game := g2hDepMateTurn1.startNextTurnAndBegin
  let g2hDepMateAfter : Game := g2hDepMateTargetTurn.startNextTurnAndBegin
  -- Consecutive turns of the same non-teammate player (extra turn -> regular turn) still expire after 1 turn:
  let gExCtrl0 : Game :=
    (miniAfterDraw.record (GameEvent.extraTurnAdded miniAfterDraw.turnNumber opp20 .current (cause := testCause))).withResolvingContext none me fun g =>
      g.setPlayerControl me opp20 (onNextTurn := true)
  let gExCtrlTurn1 : Game := gExCtrl0.startNextTurnAndBegin
  let gExCtrlTurn2 : Game := gExCtrlTurn1.startNextTurnAndBegin
  let twoHeadedCtrlAndSelfOk : Bool :=
    g2hCtrl1.log.any (·.contains "Two-Headed Giant team") &&
    !g2hCtrlMateTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.activePlayer == ⟨2⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlTeamSeat2.activePlayer == ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.activePlayer == ⟨0⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.controlOnNextTakenTurn.isEmpty &&
    !g2hDepMateTurn1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hDepMateTargetTurn.activePlayer == ⟨3⟩ &&
    g2hDepMateTargetTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hDepMateAfter.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    gExCtrlTurn1.controlsPlayer me opp20 &&
    !gExCtrlTurn2.controlsPlayer me opp20 &&
    gExCtrlTurn2.controlOnNextTakenTurn.isEmpty &&
    g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨3⟩

  -- 8c. `createEffects` with `effs.size > 1` stamps all created continuous effects with one shared `BatchId`!
  let gBatchEff0 : Game := addPermanent miniAfterDraw bear me me
  let beId := (gBatchEff0.battlefield.filter (·.name == bear.name))[0]!.id
  let preBeIdx := gBatchEff0.events.size
  let gBatchEff1 : Game := gBatchEff0.createEffects #[
    .pump beId 1 1,
    .keywordsUntilEot beId #[Keyword.flying]
  ] (cause := some testCause)
  let beBatches := (gBatchEff1.events.extract preBeIdx gBatchEff1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedCreateEffectsOk : Bool :=
    beBatches.size == 2 && beBatches[0]!.isSome && beBatches[0]! == beBatches[1]!

  mustHold "8a.twoHeadedAndDepartedOk" twoHeadedAndDepartedOk &&
  mustHold "8b.twoHeadedCtrlAndSelfOk" twoHeadedCtrlAndSelfOk &&
  mustHold "8c.batchedCreateEffectsOk" batchedCreateEffectsOk &&
  mustHold "8.replay" ([g2hTryWin, g2hMateCastOk, g2hMatePoison, g2hOppPoison, gDepDmg1, g2hCtrl1, g2hCtrlMateTurn, g2hCtrlTeamSeat1, g2hCtrlTeamSeat2, g2hCtrlAfterTeamTurn, g2hDepMate0, g2hDepMateTurn1, g2hDepMateTargetTurn, g2hDepMateAfter, gExCtrl0, gExCtrlTurn1, gExCtrlTurn2, gBatchEff1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Phase20EventAlignment

end Mtg.Engine.EventTests.Shard2
