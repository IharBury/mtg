import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkThreePlayer21 (_seed : UInt64 := 0) : Game := miniThreePlayer

section Phase23EventAlignment

def opp23 : PlayerId := ⟨1⟩

-- 1. Pause-safe continuation & library ordering: `drainPendingContinuations`
--    `interpWait?`-before-`outerPendingReplacements`, non-mana `payWard`
--    `.afterWardResolved`-before-`outerCont?`, `beginResolutionCastTargets`
--    post-`becomeCast` pause chaining, `moveIdsInOrder` `.fromTop` offsets, and
--    `triggerLootLandEntersTapped` graveyard-only check.
namespace Part4G14

-- 1a. `drainPendingContinuations` drains `.interp` BEFORE lower `.restorePending` on `tasks`:
private def gDrain0 : Game :=
  miniAfterDraw.changes #[
    .pushContinuationFrame { resolvingContext := some (none, me) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pushTask (.interp { ctx := { controller := me }, queue := #[Instruction.gainLifeFixed 3], stack := #[] })
  ]

private def gDrain1 : Game := gDrain0.drainPendingContinuations

-- 1b. Non-mana `payWard` (`.discardCard` & `.fivePoison`) runs outer task BEFORE `.afterWardResolved` (Phase 33 Item 1):
private def gWard0 : Game :=
  let g := insertObject (insertObject miniAfterDraw bear me (.hand me)) hero me .stack (some me)
  let spId := (g.objects.filter (fun o => o.name == hero.name && o.zone == .stack))[0]!.id
  let g := g.putStackEntry me spId
  (g.changes #[
    .pushContinuationFrame { resolvingContext := some (none, opp23) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pending (.payWard me spId CostSpec.discardCard)
  ])

private def handCardId := (gWard0.player me).hand.back!

private def gWardDisc : Game := mustApply gWard0 me (.discard handCardId)

private def gWardPsn0 : Game :=
  let spId := gWard0.stack[0]!.objectId
  gWard0.change (.pending (.payWard me spId (CostSpec.getPoisonCounters 5)))

private def gWardPsn : Game := mustApply gWardPsn0 me .pay

-- 1c. `beginResolutionCastTargets`: 0-mana untargeted exiled creature cast via `.mayCastExiledElseDamage`
--     preserves outer continuation after `becomeCast` without losing the outer continuation!
private def gResCast0 : Game :=
  let g := insertObject miniAfterDraw { bear with manaCost := ManaCost.empty } me .exile
  let exId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id
  g.changes #[
    .pushContinuationFrame { resolvingContext := some (none, me) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pending (.resolutionChoice me (.castDuringResolution {
      eligible := #[exId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
    }))
  ]

private def exCastId := (gResCast0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gResCast1 : Game := mustApply gResCast0 me (.cast exCastId)

-- 1d. `moveIdsInOrder` / `moveIdsInOrderLoop` `.fromTop` offsets preserve bottom-group ordering across pauses:
private def cTop : CardDef := { bear with name := "Phase23 Top" }

private def cBot : CardDef := { bear with name := "Phase23 Bot" }

private def cIns1 : CardDef := { bear with name := "Phase23 Ins1" }

private def cIns2 : CardDef := { bear with name := "Phase23 Ins2" }

private def gLib0 : Game :=
  insertObject (insertObject (insertObject (insertObject miniAfterDraw cBot me (.library me)) cTop me (.library me)) cIns1 me (.graveyard me)) cIns2 me (.graveyard me)

private def ins1Id := (gLib0.objects.filter (·.name == "Phase23 Ins1"))[0]!.id

private def ins2Id := (gLib0.objects.filter (·.name == "Phase23 Ins2"))[0]!.id

private def gLibSync : Game := gLib0.moveIdsInOrder #[ins1Id, ins2Id] (.library me) (cause := some testCause)

-- Resumed `moveIdsInOrderLoop` when `ins1Id` entered `.library me` vs when `ins1Id` was exiled instead:
private def gLibResumed : Game :=
  let (g1, _) := gLib0.move ins1Id (.library me) none (libraryPosition := some .bottom) (cause := some testCause)
  g1.moveIdsInOrderLoop #[ins2Id] (.library me) "" (some testCause) 0 (some (ins1Id, .library me))

private def gLibRedirected : Game :=
  let (g1, _) := gLib0.move ins1Id .exile none (cause := some testCause)
  g1.moveIdsInOrderLoop #[ins2Id] (.library me) "" (some testCause) 0 (some (ins1Id, .library me))

-- 1e. `.lootLandEntersTapped`: exiled discard (`.exileInsteadOfGraveyard`) does NOT put the land onto `.battlefield`!
private def lootLandDef : CardDef := { forest with name := "Phase23 Loot Forest" }

private def gLoot0 : Game :=
  let g := miniAfterDraw
  let g := (g.player me).hand.foldl (fun acc hid => (acc.move hid .exile none (cause := some testCause)).1) g
  let g := insertObject (insertObject g bear me (.library me)) lootLandDef me (.library me)
  g.createEffect (.replacement {
    id := { kind := .exileOppDeath }
    source := none, controller := some opp23, affectedPlayer := me
    kind := .exileInsteadOfGraveyard none }) (cause := some testCause)

private def gLoot1 : Game := gLoot0.applyTriggeredAbility me (TriggeredAbility.mkTrigger .thisEnters Effect.triggerLootLandEntersTapped) none

private def lootHandLand := ((gLoot1.player me).hand.filter (fun id => (gLoot1.object! id).name == "Phase23 Loot Forest"))[0]!

private def gLoot2 : Game := mustApply gLoot1 me (.discard lootHandLand)

#guard
  let drainOrderOk : Bool :=
    (gDrain1.player me).life == (miniAfterDraw.player me).life + 3 &&
    gDrain1.pending == .scry me 1 &&
    gDrain1.tasks.isEmpty
  let wardOrderOk : Bool :=
    gWardDisc.pending == .scry me 1 &&
    gWardDisc.tasks == #[.driver .afterWard] &&
    gWardPsn.pending == .scry me 1 &&
    gWardPsn.tasks == #[.driver .afterWard] &&
    (gWardPsn.player me).poison == 5
  let resCastChainOk : Bool :=
    gResCast1.stack.size == 1 &&
    gResCast1.pending == .scry me 1
  mustHold "1a.drainOrderOk" drainOrderOk &&
  mustHold "1b.wardOrderOk" wardOrderOk &&
  mustHold "1c.resCastChainOk" resCastChainOk

#guard
  let libNames := (gLibSync.player me).library.map (fun id => (gLibSync.object! id).name)
  -- Bottom of library is `[0]!`: `Ins1` is `[0]!`, `Ins2` is `[1]!` (`fromTop (libSize - 1)`).
  let libHead := libNames.extract 0 2
  let resumedHead := ((gLibResumed.player me).library.map (fun id => (gLibResumed.object! id).name)).extract 0 2
  let redirectedBottom := (gLibRedirected.object! (gLibRedirected.player me).library[0]!).name
  let fromTopOffsetOk : Bool :=
    libHead == #["Phase23 Ins1", "Phase23 Ins2"] &&
    resumedHead == #["Phase23 Ins1", "Phase23 Ins2"] &&
    redirectedBottom == "Phase23 Ins2"
  let lootGyOnlyOk : Bool :=
    !(gLoot2.battlefield.any (·.name == "Phase23 Loot Forest")) &&
    gLoot2.objects.any (fun o => o.name == "Phase23 Loot Forest" && o.zone == .exile)
  mustHold "1d.fromTopOffsetOk" fromTopOffsetOk &&
  mustHold "1e.lootGyOnlyOk" lootGyOnlyOk

#guard
  mustHold "1.replay" ([gDrain1, gWardDisc, gWardPsn, gResCast1, gLibSync, gLibResumed, gLibRedirected, gLoot2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G14

-- 2. Sequential multi-target CR 608.2b legality across replacement pauses & CR 615.6 deferred damage logs.
namespace Part4G15

-- 2a. Multi-target `countersOnCreatureTargetsLoop` pauses on target 0's replacement choice BEFORE putting counters on target 1:
private def gSeqTgt0 : Game :=
  let g := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let rAdd : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨981⟩ }
  let rMul : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨982⟩ }
  let g := g.createEffect (.replacement {
    id := rAdd, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut (some bId) (some .plusOnePlusOne) (add := 1) (mult := 1) }) (cause := some testCause)
  g.createEffect (.replacement {
    id := rMul, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut (some bId) (some .plusOnePlusOne) (add := 0) (mult := 2) }) (cause := some testCause)

private def t0Id := (gSeqTgt0.battlefield.filter (·.name == bear.name))[0]!.id

private def t1Id := (gSeqTgt0.battlefield.filter (·.name == hero.name))[0]!.id

private def rAdd23 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨981⟩ }

private def gSeqPaused : Game :=
  gSeqTgt0.withBatch (some testCause) fun g =>
    g.applyEffect me {
      targets := TargetSpec.creature.asUpTo 2
      body := Instruction.putCounters .allTargets .plusOnePlusOne (.const 1)
    } #[.permanent t0Id, .permanent t1Id]

private def gSeqDone : Game := mustApply gSeqPaused me (.chooseReplacement rAdd23)

-- 2b. CR 615.6 prevented damage (`dealt == 0`) suppresses damage logs in `dealDamageLoseIndestructibleExileTo`
--     and unified `.damage (.deal ... (.players .opponent) ...)`!
private def gPrev0 : Game :=
  let g := addPermanent miniAfterDraw bear opp23 opp23
  let oppBearId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let prevSpec : PreventionSpec := {
    id := { kind := .preventAllDamageToPermanent, object := some oppBearId }
    source := some oppBearId, controller := some opp23, affectedPlayer := opp23
    kind := .preventAllDamageToPermanent oppBearId }
  (g.createEffect (.prevention prevSpec) (cause := some testCause)).createEffect
    (.protectionFromEverything opp23) (cause := some testCause)

private def oppBearId23 := (gPrev0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSmitePrev : Game :=
  gPrev0.applyEffect me (Effect.dealDamageLoseIndestructibleExile 2) #[.permanent oppBearId23]
    (sourceId := some oppBearId23)

private def gOppDmgPrev : Game :=
  gPrev0.applyEffect me { body := Instruction.dealDamageFixed (.players .opponents) 2 } #[]

#guard
  let pausedBeforeSecond : Bool :=
    (match gSeqPaused.pending with | .chooseReplacement p _ => p == me | _ => false) &&
    (gSeqPaused.object! t1Id).status.plusOnePlusOne == 0
  let seqTargetsOk : Bool :=
    pausedBeforeSecond &&
    gSeqDone.pending == .none &&
    (gSeqDone.object! t0Id).status.plusOnePlusOne == 4 &&
    (gSeqDone.object! t1Id).status.plusOnePlusOne == 1
  let prePermLog := gPrev0.log.size
  let preOppLog := gPrev0.log.size
  let smiteLogs := gSmitePrev.log.extract prePermLog gSmitePrev.log.size
  let oppDmgLogs := gOppDmgPrev.log.extract preOppLog gOppDmgPrev.log.size
  let preventedNoSideEffectOk : Bool :=
    smiteLogs.any (·.contains "loses indestructible") &&
    !(smiteLogs.any (·.contains "is dealt")) &&
    !(oppDmgLogs.any (·.contains "deals"))
  mustHold "2a.seqTargetsOk" seqTargetsOk &&
  mustHold "2b.preventedNoSideEffectOk" preventedNoSideEffectOk

#guard
  -- 2c. CR 614.6 arrival gating on Clash of Elements (`logPutOnOwnerLibrary` / `clashOfElements`)
  --     and `Interpreter` `handDiscard` / `.logHandDiscard` when replaced to `.exile`:
  let gTopExiled : Game :=
    let g := addPermanent miniAfterDraw bear opp23 opp23
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let (g, _) := g.move bid .exile none (cause := some testCause)
    g.stepPostStep (.logPutOnOwnerLibrary bid opp23 bear.name true none)
  let clashShockDef23 : CardDef := {
    forest with
    name := "Phase23 Clash Linked Shock"
    staticAbilities := #[.entersTappedUnlessPayLife 2]
  }
  let gTopPaused0 : Game :=
    let g := addPermanent (insertObject miniAfterDraw clashShockDef23 me .exile) bear opp23 opp23
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let exId := (g.objects.filter (fun o => o.name == "Phase23 Clash Linked Shock" && o.zone == .exile))[0]!.id
    let g := g.change (.object bid (.pushLinkedExile exId))
    let g := g.applyEffect me clashOfElements.spellAbility.get!.effect #[.permanent bid]
    mustApply g opp23 .chooseTop
  let gTopPausedDone : Game :=
    match gTopPaused0.pending with
    | .chooseReplacement p cs => mustApply gTopPaused0 p (.chooseReplacement cs[0]!)
    | _ => gTopPaused0
  let idHdExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨988⟩ }
  let idHdExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨989⟩ }
  let gHdSync0 : Game :=
    miniAfterDraw.createEffect
      (.replacement { id := idHdExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  let preHdSyncLog := gHdSync0.log.size
  let hdSyncCard := (gHdSync0.player me).hand.back!
  let gHdSync1 : Game := gHdSync0.discardFromHand me hdSyncCard
  let gHdPause0 : Game :=
    gHdSync0.createEffect
      (.replacement { id := idHdExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  let preHdPauseLog := gHdPause0.log.size
  let hdPauseCard := (gHdPause0.player me).hand.back!
  let gHdPause1 : Game := gHdPause0.discardFromHand me hdPauseCard
  let gHdPause2 : Game := mustApply gHdPause1 me (.chooseReplacement idHdExA)
  let preHdNormLog := miniAfterDraw.log.size
  let gHdNorm : Game := miniAfterDraw.discardFromHand me (miniAfterDraw.player me).hand.back!
  let dfhSyncCard := (gHdSync0.player me).hand.back!
  let preDfhSyncLog := gHdSync0.log.size
  let gDfhSync : Game := gHdSync0.discardFromHand me dfhSyncCard
  let dpcPauseCard := (gHdPause0.player me).hand.back!
  let gDpcPause0 : Game := gHdPause0.beginDiscardCards #[me]
  let preDpcPauseLog := gDpcPause0.log.size
  let gDpcPause1 : Game := mustApply gDpcPause0 me (.discard dpcPauseCard)
  let gDpcPause2 : Game := mustApply gDpcPause1 me (.chooseReplacement idHdExA)
  let sacSelfEff : Effect := { body := Instruction.sacrifice .this }
  let gSacChSync0 : Game := addPermanent gHdSync0 bear me me
  let sacChSyncId := (gSacChSync0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChSyncLog := gSacChSync0.log.size
  let gSacChSync1 : Game :=
    gSacChSync0.applyAbilityEffect me sacSelfEff #[] (some sacChSyncId)
  let gSacChPause0 : Game := addPermanent gHdPause0 bear me me
  let sacChPauseId := (gSacChPause0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChPauseLog := gSacChPause0.log.size
  let gSacChPause1 : Game :=
    gSacChPause0.applyAbilityEffect me sacSelfEff #[] (some sacChPauseId)
  let gSacChPause2 : Game := mustApply gSacChPause1 me (.chooseReplacement idHdExA)
  let gSacChNorm0 : Game := addPermanent miniAfterDraw bear me me
  let sacChNormId := (gSacChNorm0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChNormLog := gSacChNorm0.log.size
  let gSacChNorm1 : Game :=
    gSacChNorm0.applyAbilityEffect me sacSelfEff #[] (some sacChNormId)
  let clashAndHandDiscardArrivalOk : Bool :=
    (gTopExiled.player opp23).life == 20 &&
    !gTopExiled.log.any (·.contains "on the top of their library") &&
    (gTopPaused0.player opp23).life == 20 &&
    (gTopPausedDone.player opp23).life == 18 &&
    gTopPausedDone.log.any (·.contains s!"puts {bear.name} on the top of their library") &&
    (gHdSync1.followMovedToZone? hdSyncCard (· == .exile)).isSome &&
    !(gHdSync1.log.extract preHdSyncLog gHdSync1.log.size).any (·.contains "discards ") &&
    (match gHdPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gHdPause2.followMovedToZone? hdPauseCard (· == .exile)).isSome &&
    !(gHdPause2.log.extract preHdPauseLog gHdPause2.log.size).any (·.contains "discards ") &&
    (gHdNorm.log.extract preHdNormLog gHdNorm.log.size).any (·.contains "discards ") &&
    (gDfhSync.followMovedToZone? dfhSyncCard (· == .exile)).isSome &&
    !(gDfhSync.log.extract preDfhSyncLog gDfhSync.log.size).any (·.contains "discards ") &&
    (gDpcPause2.followMovedToZone? dpcPauseCard (· == .exile)).isSome &&
    !(gDpcPause2.log.extract preDpcPauseLog gDpcPause2.log.size).any (·.contains "discards ") &&
    (gSacChSync1.followMovedToZone? sacChSyncId (· == .exile)).isSome &&
    !(gSacChSync1.log.extract preSacChSyncLog gSacChSync1.log.size).any (·.contains "is sacrificed") &&
    (gSacChPause2.followMovedToZone? sacChPauseId (· == .exile)).isSome &&
    !(gSacChPause2.log.extract preSacChPauseLog gSacChPause2.log.size).any (·.contains "is sacrificed") &&
    (gSacChNorm1.log.extract preSacChNormLog gSacChNorm1.log.size).any (·.contains "is sacrificed")
  mustHold "2c.clashAndHandDiscardArrivalOk" clashAndHandDiscardArrivalOk &&
  mustHold "2.replay" ([gSeqPaused, gSeqDone, gSmitePrev, gOppDmgPrev,
      gTopExiled, gTopPaused0, gTopPausedDone, gHdSync1, gHdPause1, gHdPause2, gHdNorm,
      gDfhSync, gDpcPause1, gDpcPause2, gSacChSync1, gSacChPause1, gSacChPause2, gSacChNorm1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G15

-- 3. 0-mana `sneakAttacker` bounce, reduced-`{0}` `activateAbility` `CastEvent.announced`,
--    spell-sacrifice `CastEvent.announced`, CR 106.6 `fromTreasure` & `.cantNonartifact`, and
--    `payWard` / `payOrLetCounter` `manaSpentOn` provenance.
namespace Part4G16

-- 3a. 0-mana `sneakAttacker` returns the unblocked attacker to hand and records `costs := #[.sneak atkId ...]`:
private def zeroSneakDef : CardDef := {
  bear with
  name := "Phase23 Zero Sneak"
  keywords := #[.sneak CostSpec.empty]
}

private def gSnk0 : Game :=
  let g := insertObject (addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me) zeroSneakDef me (.hand me)
  let atkId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let g := mustApply (mustApply (g.beginStep .beginningOfCombat) me .pass) opp23 .pass
  let g := mustApply g me (.declareAttackers #[atkId] none #[] #[])
  let g := mustApply (mustApply g me .pass) opp23 .pass
  mustApply g opp23 (.declareBlockers #[])

private def snkAtkId := (gSnk0.battlefield.filter (·.name == bear.name))[0]!.id

private def snkCardId := (gSnk0.objects.filter (fun o => o.name == "Phase23 Zero Sneak" && o.zone == .hand me))[0]!.id

private def gSnk1 : Game := mustApply (mustApply gSnk0 me (.castWithSneak snkCardId snkAtkId)) me .pay

-- 3b. Activated ability reduced from `{1}` to `{0}` (with no tap cost) finishes immediately and records `CastEvent.announced`!
private def oneManaArt23 : CardDef := {
  name := "Phase23 Zeroed Activator"
  types := #[.artifact]
  subtypes := #[.equipment]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)]
    costReductions := #[ActivationCostReduction.perEquipment 1]
    effect := Effect.draw 1
  }]
}

private def gRedAb0 : Game := addPermanent miniAfterDraw oneManaArt23 me me

private def actArtId := (gRedAb0.battlefield.filter (·.name == "Phase23 Zeroed Activator"))[0]!.id

private def gRedAb1 : Game := mustApply gRedAb0 me (.activate actArtId 0)

-- 3c. Spell with `additionalCostSacrificeCreature` records `CastEvent.announced` `costs := #[.sacrifice sacId]`!
private def sacSpellDef23 : CardDef := {
  name := "Phase23 Sac Sorcery"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := Effect.draw 1, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
}

private def gSacSp0 : Game := insertObject (addPermanent miniAfterDraw bear me me) sacSpellDef23 me (.hand me)

private def sacVictimId := (gSacSp0.battlefield.filter (·.name == bear.name))[0]!.id

private def sacSpCardId := (gSacSp0.player me).hand.back!

private def gSacSp1 : Game :=
  mustApply (mustApply (mustApply gSacSp0 me (.cast sacSpCardId)) me .pay) me (.sacrifice sacVictimId)

#guard
  let preSnkIdx := gSnk0.events.size
  let zeroSneakOk : Bool :=
    (gSnk1.player me).hand.any (fun id => (gSnk1.object! id).name == bear.name) &&
    !(gSnk1.battlefield.any (·.id == snkAtkId)) &&
    (gSnk1.events.extract preSnkIdx gSnk1.events.size).any (fun e =>
      match e.change with
      | .rules (.cast (.announced _ _ _ costs)) =>
        costs == #[.sneak snkAtkId (some (.player opp23))]
      | _ => false)
  let preRedAbIdx := gRedAb0.events.size
  let reducedActivateAnnouncedOk : Bool :=
    gRedAb1.pending == .none &&
    gRedAb1.stack.size == 1 &&
    (gRedAb1.events.extract preRedAbIdx gRedAb1.events.size).any (fun e =>
      match e.change with | .rules (.cast (.abilityActivated ..)) => true | _ => false)
  let preSacSpIdx := gSacSp0.events.size
  let sacSpellAnnouncedOk : Bool :=
    (gSacSp1.events.extract preSacSpIdx gSacSp1.events.size).any (fun e =>
      match e.change with
      | .rules (.cast (.announced _ _ _ costs)) => costs == #[.sacrifice sacVictimId]
      | _ => false)
  mustHold "3a.zeroSneakOk" zeroSneakOk &&
  mustHold "3b.reducedActivateAnnouncedOk" reducedActivateAnnouncedOk &&
  mustHold "3c.sacSpellAnnouncedOk" sacSpellAnnouncedOk

#guard
  -- 3d. CR 106.6 `fromTreasure` provenance does NOT preempt `.elf`, `.cantNonartifact` pays Ward/counter but NOT non-artifact spell,
  --     and `payWard` / `payOrLetCounter` do NOT credit `manaSpentOn` to the targeted `spellId`!
  let poolTreasureAndElf : ManaPool :=
    (({} : ManaPool).addUnits #[
      { mana := .colored .red, fromTreasure := true },
      { mana := .colored .green, restriction := some .elf }
    ])
  let elfSpend : ManaSpend := ManaSpend.forSpell #[.creature] #[] #[.elf]
  let afterElfGeneric := poolTreasureAndElf.pay? (ManaCost.ofGeneric 1) (spend := elfSpend)
  let poolCantNonart : ManaPool :=
    ({} : ManaPool).addUnits #[{ mana := .colored .blue, restriction := some .cantNonartifact }]
  let manaPriorityAndRestrOk : Bool :=
    afterElfGeneric.any (fun p => p.units.size == 1 && p.units[0]!.fromTreasure && p.units[0]!.restriction.isNone) &&
    !poolCantNonart.canPay (ManaCost.ofGeneric 1) (spend := ManaSpend.forSpell #[.creature]) &&
    poolCantNonart.canPay (ManaCost.ofGeneric 1)
  let gWardMana0 : Game :=
    let g := insertObject miniAfterDraw bear me .stack (some me)
    let targetSpId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
    let wardPermG := addPermanent (g.putStackEntry me targetSpId) hero opp23 opp23
    let wardPermId := (wardPermG.battlefield.filter (·.name == hero.name))[0]!.id
    let wardPermG := wardPermG.addManaUnits me #[{ mana := .colored .blue, restriction := some .cantNonartifact }]
      (cause := testCause)
    wardPermG.changes #[
      .pushContinuationFrame { resolvingContext := some (some wardPermId, opp23) },
      .pending (.payWard me targetSpId (CostSpec.ofGeneric 1))
    ]
  let targetSpId23 := gWardMana0.stack[0]!.objectId
  let gWardMana1 : Game := mustApply gWardMana0 me .payGeneric
  let wardManaProvenanceOk : Bool :=
    manaPriorityAndRestrOk &&
    GameEvent.manaSpentOn gWardMana1.events targetSpId23 == 0
  mustHold "3d.wardManaProvenanceOk" wardManaProvenanceOk &&
  mustHold "3.replay" ([gSnk1, gRedAb1, gSacSp1, gWardMana1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G16

-- 4. `equipWorthy` / `equipSubtype` per-ability target fidelity, face-down Morph casting &
--    special-action Layer-6 ability indexing, face-up stack-copy `copiable`, and self-dies triggers.
namespace Part4G17

-- 4a. Equipment with both `equipWorthyAbility` (idx 0) and `equipAbility` (idx 1):
--     idx 1 equips non-worthy Bear; idx 0 targets worthy Hero, and fizzles at CR 608.2b if Hero becomes Villain!
private def dualEquipDef : CardDef := {
  name := "Phase23 Hammer"
  types := #[.artifact]
  subtypes := #[.equipment]
  activatedAbilities := #[
    equipWorthyAbility ManaCost.empty,
    equipAbility ManaCost.empty
  ]
}

private def worthyHeroDef : CardDef := {
  hero with
  name := "Phase23 Worthy Hero"
  manaCost := ManaCost.ofColor .white
  supertypes := #[.legendary]
}

private def gEq0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw dualEquipDef me me) bear me me) worthyHeroDef me me

private def hammerId := (gEq0.battlefield.filter (·.name == "Phase23 Hammer"))[0]!.id

private def eqBearId := (gEq0.battlefield.filter (·.name == bear.name))[0]!.id

private def eqWorthyId := (gEq0.battlefield.filter (·.name == "Phase23 Worthy Hero"))[0]!.id

private def gPlainEq : Game := (mustApply (mustApply gEq0 me (.activate hammerId 1)) me (.target (.permanent eqBearId))).resolveTop

private def gWorthyStack : Game := mustApply (mustApply gEq0 me (.activate hammerId 0)) me (.target (.permanent eqWorthyId))

-- Make `eqWorthyId` Villain in Layer 4 before `equipWorthy` resolves -> no longer worthy -> fizzles!
private def gWorthyVillain : Game :=
  (gWorthyStack.createEffect (.layered (.objects #[eqWorthyId]) (.types .add #[] #[.villain] #[]) .untilEndOfTurn)
    (cause := some testCause)).resolveTop

-- 4b. Face-down Morph casting when front face is a targetless Sorcery, plus Layer-6 ability + CR 702.61b turn-face-up on face-down permanent!
private def morphSorcDef : CardDef := {
  name := "Phase23 Morph Sorcery"
  manaCost := ManaCost.ofColor .blue
  types := #[.sorcery]
  keywords := #[.morph CostSpec.empty]
  spellAbility := some { effect := (Effect.canonicalDestroy .creature) } -- no creatures in play!
}

private def elfLooterDef : CardDef := {
  bear with
  name := "Phase23 Gy Elf"
  subtypes := #[.elf]
  activatedAbilities := #[{ cost := CostSpec.empty, effect := Effect.draw 1 }]
}

private def gMphCast0 : Game := (insertObject miniAfterDraw morphSorcDef me (.hand me)).addMana me .colorless 3

private def mphSorcId := (gMphCast0.player me).hand.back!

private def gMphProposed : Game := mustApply gMphCast0 me (.cast mphSorcId)

private def gMphOnBf : Game := (mustApply (mustApply gMphProposed me (.announceAlternativeCast true)) me .pay).resolveTop

private def fdPermId := (gMphOnBf.battlefield.filter (·.status.faceDown))[0]!.id

-- Grant `.copyActivatedFromGySubtype .elf` in Layer 6 with `elfLooterDef` in graveyard -> `[morphAb, drawAb]`!
private def gFdLayer6 : Game :=
  let g := insertObject gMphOnBf elfLooterDef me (.graveyard me)
  g.createEffect (.layered (.objects #[fdPermId])
    (.abilities { staticAbilities := #[.copyActivatedFromGySubtype .elf] } .none) .untilEndOfTurn)
    (cause := some testCause)

-- Activate index 1 (Layer-6 granted `draw 1`) while face down -> goes on stack!
private def gFdAct1 : Game := mustApply gFdLayer6 me (.activate fdPermId 1)

#guard
  let worthyRejectsBear : Bool := !(mustApply gEq0 me (.activate hammerId 0) |>.apply me (.target (.permanent eqBearId))).isOk
  let equipFidelityOk : Bool :=
    worthyRejectsBear &&
    (gPlainEq.object! hammerId).attachedTo == some eqBearId &&
    (gWorthyVillain.object! hammerId).attachedTo.isNone
  let splitEnablerDef : CardDef := {
    bear with
    name := "Phase23 Split Enabler"
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let frontFaceRejected : Bool := !(gMphProposed.apply me (.announceAlternativeCast false)).isOk
  let fdAbs := gFdLayer6.activatedAbilitiesOf (gFdLayer6.object! fdPermId)
  -- Put a split-second instant on the stack: index 0 (`turnFaceUp` special action) is STILL legal (CR 702.61b)!
  let gFdSplit : Game :=
    let g := addPermanent (insertObject gFdLayer6 shock me .stack (some me)) splitEnablerDef me me
    let spId := (g.objects.filter (fun o => o.name == shock.name && o.zone == .stack))[0]!.id
    g.putStackEntry me spId
  let morphSpecialAllowedUnderSplit : Bool :=
    gFdSplit.splitSecondOnStack &&
    gFdSplit.canActivate me (gFdSplit.object! fdPermId) fdAbs[0]! &&
    !gFdSplit.canActivate me (gFdSplit.object! fdPermId) fdAbs[1]!
  let morphAndLayer6Ok : Bool :=
    frontFaceRejected &&
    fdAbs.size == 2 &&
    gFdAct1.stack.size == 1 &&
    (gFdAct1.object! fdPermId).status.faceDown &&
    morphSpecialAllowedUnderSplit
  mustHold "4a.equipFidelityOk" equipFidelityOk &&
  mustHold "4b.morphAndLayer6Ok" morphAndLayer6Ok

#guard
  -- 4c. Face-up `copyStackSpell` preserves `printed`, and non-`"another"` `.creatureYouControlDies` self-triggers!
  let gCopyFace0 : Game :=
    let g := insertObject miniAfterDraw shock me .stack (some me)
    let sid := (g.objects.filter (fun o => o.name == shock.name && o.zone == .stack))[0]!.id
    (g.putStackEntry me sid).setStackEntryTargets sid #[.player opp23]
  let origShockId := gCopyFace0.stack[0]!.objectId
  let gCopyFace1 : Game := (gCopyFace0.copyStackSpellWithId (gCopyFace0.object! origShockId) me).1
  let copyShockObj := gCopyFace1.object! gCopyFace1.stack.back!.objectId
  let selfDiesDef : CardDef := {
    bear with
    name := "Phase23 Self Dies"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .creatureYouControlDies { body := Instruction.gainLifeFixed 2 }
    ]
  }
  let gSelfDies0 : Game := addPermanent miniAfterDraw selfDiesDef me me
  let sdId := (gSelfDies0.battlefield.filter (·.name == "Phase23 Self Dies"))[0]!.id
  let gSelfDies1 : Game := gSelfDies0.destroyPermanent (gSelfDies0.object! sdId)
  let copyAndSelfDiesOk : Bool :=
    copyShockObj.printed.name == shock.name &&
    gSelfDies1.waitingTriggers.size == 1 &&
    gSelfDies1.waitingTriggers[0]!.source.id == sdId
  mustHold "4c.copyAndSelfDiesOk" copyAndSelfDiesOk &&
  mustHold "4.replay" ([gPlainEq, gWorthyVillain, gMphOnBf, gFdAct1, gCopyFace1, gSelfDies1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G17

-- 5. Shockland `n ≤ life < 2 * n` CR 616.1 re-entry, CR 616.1c->616.1e Clone copying `entersTapped`,
--    unified CR 616.1g ETB counter evaluation, CR 614.12 simultaneous lord isolation, and
--    single-prompt batched `replaceTokenCreationChoice`.
namespace Part4G18

-- 5a. Shockland (`entersTappedUnlessPayLife := some 2`) at `life == 3` (`2 ≤ life < 4`) alongside competing ETB effect:
--     paying 2 life drops `life` to 1, and CR 616.1 loop re-entry does NOT re-offer `entersTappedSelf`!
private def shockLand23 : CardDef := { forest with name := "Phase23 Shock", staticAbilities := #[.entersTappedUnlessPayLife 2] }

private def gShk0 : Game :=
  let g := insertObject (miniAfterDraw.loseLife me 17 (cause := some testCause)) shockLand23 me (.hand me)
  g.createEffect (.replacement {
    id := { kind := .entersWithExtraCounters }
    source := none, controller := some me, affectedPlayer := me
    kind := .entersWithExtraCounters none .charge 1 }) (cause := some testCause)

private def shkHandId := (gShk0.player me).hand.back!

private def gShk1 : Game := mustApply gShk0 me (.playLand shkHandId)

private def gShk2 : Game :=
  match gShk1.pending with
  | .chooseReplacement _ cs =>
    match cs.find? (fun r => r.kind == .entersUntappedPayLife 2) with
    | some payRid => mustApply gShk1 me (.chooseReplacement payRid)
    | none => gShk1
  | _ => gShk1

-- 5b. CR 616.1c -> 616.1e: untapped card entering as a copy of a tapped-entering creature enters TAPPED!
private def tappedTargetDef : CardDef := { bear with name := "Phase23 Tapped Template", staticAbilities := #[.entersTapped] }

private def untappedCloneCard : CardDef := { hero with name := "Phase23 Untapped Clone" }

private def gCln0 : Game :=
  let g := insertObject miniAfterDraw untappedCloneCard me (.hand me)
  let cid := (g.player me).hand.back!
  let g := g.createEffect (.replacement {
    id := { kind := .entersAsCopy }, source := none, controller := some me, affectedPlayer := me
    kind := .entersAsCopy none tappedTargetDef }) (cause := some testCause)
  (g.putOntoBattlefield cid me (cause := some testCause)).1

-- 5c. Unified CR 616.1g ETB counter evaluation (`1` printed + `1` extra under `+1` `modifyCountersPut` => `3`, NOT `4`)
--     AND CR 614.12 simultaneous batch isolation (`Doc Samson` co-entering with `1`-counter creature => `1`, NOT `2`)!
private def oneCounterBear : CardDef := { bear with name := "Phase23 Counter Bear", staticAbilities := #[.entersWithPlusOneCounters 1] }

private def gUnif0 : Game :=
  let g := insertObject miniAfterDraw oneCounterBear me (.hand me)
  let cid := (g.player me).hand.back!
  let g := g.createEffect (.replacement {
    id := { kind := .entersWithExtraCounters }, source := none, controller := some me, affectedPlayer := me
    kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)
  let g := g.createEffect (.replacement {
    id := { kind := .extraCounterOnPermanents }, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut none (some .plusOnePlusOne) (add := 1) (mult := 1) }) (cause := some testCause)
  (g.putOntoBattlefield cid me (cause := some testCause)).1

private def docLord23 : CardDef := { bear with name := "Phase23 CoEntering Doc", staticAbilities := #[.extraCounterOnPermanents] }

private def gSimEtb0 : Game :=
  let g := insertObject (insertObject miniAfterDraw docLord23 me (.hand me)) oneCounterBear me (.hand me)
  let h := (g.player me).hand
  let docH := h[h.size - 2]!
  let bearH := h[h.size - 1]!
  g.withBatch (some testCause) fun g =>
    let (g, _) := g.putOntoBattlefield docH me (cause := some testCause)
    (g.putOntoBattlefield bearH me (cause := some testCause)).1

#guard
  let shkPerm := (gShk2.battlefield.filter (·.name == "Phase23 Shock"))[0]!
  let shockReentryOk : Bool :=
    (gShk2.player me).life == 1 &&
    !shkPerm.status.tapped &&
    shkPerm.status.counterCount .charge == 1
  let clnPerm := (gCln0.battlefield.filter (·.name == "Phase23 Tapped Template"))[0]!
  let cloneTappedTierOk : Bool := clnPerm.status.tapped
  let unifCounters := (gUnif0.battlefield.filter (·.name == "Phase23 Counter Bear"))[0]!.status.plusOnePlusOne
  let simBearCounters := (gSimEtb0.battlefield.filter (·.name == "Phase23 Counter Bear"))[0]!.status.plusOnePlusOne
  let etbCountersAndIsoOk : Bool :=
    unifCounters == 3 &&
    simBearCounters == 1
  mustHold "5a.shockReentryOk" shockReentryOk &&
  mustHold "5b.cloneTappedTierOk" cloneTappedTierOk &&
  mustHold "5c.etbCountersAndIsoOk" etbCountersAndIsoOk

#guard
  -- 5d. Batched multi-token `createKindTokens me .food 2` with two non-commuting token replacements prompts ONCE!
  let rBecomeDragon : ReplacementId := { kind := .artifactTokensBecomeDragons, object := some ⟨991⟩ }
  let rExtraFood : ReplacementId := { kind := .foodAlsoCreatesTreasure, object := some ⟨992⟩ }
  let gTok0 : Game :=
    let g := miniAfterDraw.createEffect (.replacement {
      id := rBecomeDragon, source := none, controller := some me, affectedPlayer := me
      kind := .artifactTokensBecome me Game.dragon55flyingToken }) (cause := some testCause)
    g.createEffect (.replacement {
      id := rExtraFood, source := none, controller := some me, affectedPlayer := me
      kind := .createExtraTokenWithFood me treasureToken }) (cause := some testCause)
  let gTokPaused : Game := gTok0.createKindTokens me .food 2 (cause := some testCause)
  let gTokDone : Game := mustApply gTokPaused me (.chooseReplacement rExtraFood)
  let gTokDoneAlt : Game := mustApply gTokPaused me (.chooseReplacement rBecomeDragon)
  let batchedMultiTokenOk : Bool :=
    (match gTokPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gTokDone.pending == .none &&
    (gTokDone.battlefield.filter (·.name == "Dragon")).size == 4 &&
    gTokDoneAlt.pending == .none &&
    (gTokDoneAlt.battlefield.filter (·.name == "Dragon")).size == 2
  mustHold "5d.batchedMultiTokenOk" batchedMultiTokenOk &&
  mustHold "5.replay" ([gShk2, gCln0, gUnif0, gSimEtb0, gTokPaused, gTokDone, gTokDoneAlt].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G18

-- 6. CR 702.26g–h nested & direct+indirect phasing, batched Saga lore counters, CR 121.2c APNAP
--    `twoPlayersEachDraw`, CR 810 2HG shared life / first-turn draw skip / shared poison,
--    simultaneous CR 704.3 SBA before `pl.lost`, and `EventObject.blockingIds` LKI reconstruction.
namespace Part4G19

-- 6a. CR 702.26g–h: direct+indirect collapse (`#[host, eq]` -> `eq.status.phasedWith == some host`) & nested chain!
private def eqA23 : CardDef := { name := "Phase23 EqA", types := #[.artifact], subtypes := #[.equipment] }

private def auraOnArt23 : CardDef := aura "Phase23 ArtAura" ManaCost.empty "Enchant artifact or non-Aura enchantment"

private def gPh0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) eqA23 me me) auraOnArt23 me me

private def phHost := (gPh0.battlefield.filter (·.name == bear.name))[0]!.id

private def phEq := (gPh0.battlefield.filter (·.name == "Phase23 EqA"))[0]!.id

private def phAura := (gPh0.battlefield.filter (·.name == "Phase23 ArtAura"))[0]!.id

private def gPh1 : Game := (gPh0.attachSourceTo (gPh0.object! phEq) (gPh0.object! phHost)).attachSourceTo
  (gPh0.object! phAura) (gPh0.object! phEq)

private def gPhOut : Game := gPh1.phaseOutPermanents #[gPh1.object! phHost, gPh1.object! phEq] (cause := some testCause)

private def gPhIn : Game := gPhOut.phaseInControlled me

-- 6b. Batched `addLoreAfterDrawStep` across 2 Sagas & CR 121.2c APNAP `twoPlayersEachDraw opp23 me`!
private def sagaDef23 : CardDef :=
  saga "Phase23 Saga" ManaCost.empty "" "I" #[chapter "I" "You gain 1 life." (Effect.gainLife 1)]

private def gSg0 : Game := addPermanent (addPermanent miniAfterDraw sagaDef23 me me) sagaDef23 me me

private def gSg1 : Game := gSg0.addLoreAfterDrawStep

private def gTwoDraw : Game :=
  miniAfterDraw.applyAbilityEffect me gleamingSplendor.activatedAbilities[0]!.effect
    #[.player opp23, .player me] none

-- 6c. CR 810 2HG: starting life 30, both starting teammates skip first-turn draw, shared life sync,
--     poison `.removed` spill across teammates, and team-once poison proliferate!
private def g2hStart : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 223
    startingPlayer := some 0
  } with
  | .ok g => keepOpeningHands g 30
  | .error e => panic! e

private def g2hSeat1 : Game := g2hStart.startNextTurnAndBegin

private def g2hSeat2 : Game := g2hSeat1.startNextTurnAndBegin

private def g2hLost4 : Game := g2hSeat2.loseLife ⟨0⟩ 4 (cause := some testCause)

private def g2hPsn0 : Game := g2hLost4.record (GameEvent.poisoned g2hLost4.turnNumber ⟨0⟩ 3 (cause := testCause))

private def g2hPsnSpill : Game := g2hPsn0.record
  (GameEvent.playerCounters g2hPsn0.turnNumber ⟨1⟩ .poison (.removed 2) (cause := testCause))

private def g2hProlif0 : Game := g2hPsnSpill.change (.pending (.chooseProliferate ⟨2⟩ 1))

private def g2hProlif1 : Game := mustApply g2hProlif0 ⟨2⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])

-- 6d. Simultaneous CR 704.3 SBA before `pl.lost` (in 3-player game so game continues) & `EventObject.blockingIds` LKI!
private def zeroSpirit23 : CardDef := { creature "Phase23 0/0 Spirit" ManaCost.empty #[.spirit] 0 0 with }

private def watcherAnyDies23 : CardDef := {
  bear with
  name := "Phase23 Watcher"
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger .creatureYouControlDies { body := Instruction.gainLifeFixed 1 }
  ]
}

private def g3pSba0 : Game :=
  let g := addPermanent (addPermanent mkThreePlayer21 watcherAnyDies23 ⟨2⟩ ⟨2⟩) zeroSpirit23 ⟨2⟩ ⟨2⟩
  g.loseLife ⟨1⟩ 20 (cause := some testCause)

private def g3pSba1 : Game := g3pSba0.checkSBA

private def gBlkLki0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) bear opp23 opp23

private def atkA := (gBlkLki0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id

private def atkB := (gBlkLki0.battlefield.filter (fun o => o.name == hero.name && o.controller == some me))[0]!.id

private def blkC := (gBlkLki0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp23))[0]!.id

private def blkSnapPre := gBlkLki0.snapshot (gBlkLki0.object! blkC)

private def gBlkLki1 : Game := gBlkLki0.record
  (GameEvent.blockersDeclared gBlkLki0.turnNumber opp23 #[(blkSnapPre, atkA), (blkSnapPre, atkB)])

#guard
  let phasingNestedAndCollapseOk : Bool :=
    (gPhOut.object! phHost).status.phasedOut &&
    (gPhOut.object! phHost).status.phasedWith.isNone &&
    (gPhOut.object! phEq).status.phasedOut &&
    (gPhOut.object! phEq).status.phasedWith == some phHost &&
    (gPhOut.object! phAura).status.phasedOut &&
    (gPhOut.object! phAura).status.phasedWith == some phEq &&
    !(gPhIn.object! phHost).status.phasedOut &&
    !(gPhIn.object! phEq).status.phasedOut &&
    !(gPhIn.object! phAura).status.phasedOut &&
    (gPhIn.object! phEq).attachedTo == some phHost &&
    (gPhIn.object! phAura).attachedTo == some phEq
  let preSgIdx := gSg0.events.size
  let sgBatches := (gSg1.events.extract preSgIdx gSg1.events.size).filterMap fun e =>
    match e.change with | .rules (.permanent (.counters _ .lore (.put 1) _)) => some e.batch | _ => none
  let preDrawIdx := miniAfterDraw.events.size
  let drawPlayers := (gTwoDraw.events.extract preDrawIdx gTwoDraw.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand p) (.draw _) ..)) => some p
    | _ => none
  let sagaBatchAndApnapDrawOk : Bool :=
    sgBatches.size == 2 && sgBatches[0]!.isSome && sgBatches[0]! == sgBatches[1]! &&
    drawPlayers == #[me, opp23]
  mustHold "6a.phasingNestedAndCollapseOk" phasingNestedAndCollapseOk &&
  mustHold "6b.sagaBatchAndApnapDrawOk" sagaBatchAndApnapDrawOk

#guard
  let start30Ok : Bool := g2hStart.players.all (·.life == 30)
  let skipSeat0 : Bool := g2hStart.skipsFirstDraw
  let skipSeat1 : Bool := g2hSeat1.activePlayer == ⟨1⟩ && g2hSeat1.skipsFirstDraw
  let noSkipSeat2 : Bool := g2hSeat2.activePlayer == ⟨2⟩ && !g2hSeat2.skipsFirstDraw
  let pre2hLifeIdx := g2hSeat2.events.size
  let lifeLostEvts := (g2hLost4.events.extract pre2hLifeIdx g2hLost4.events.size).filter fun e =>
    match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let twoHgAllOk : Bool :=
    start30Ok && skipSeat0 && skipSeat1 && noSkipSeat2 &&
    (g2hLost4.player ⟨0⟩).life == 26 && (g2hLost4.player ⟨1⟩).life == 26 &&
    lifeLostEvts.size == 1 &&
    g2hPsnSpill.teamPoison ⟨0⟩ == 1 &&
    g2hProlif1.teamPoison ⟨0⟩ == 2
  let sbaSimultaneousOk : Bool :=
    (g3pSba1.player ⟨1⟩).lost &&
    (g3pSba1.player ⟨1⟩).leftTheGame &&
    !(g3pSba1.battlefield.any (·.name == "Phase23 0/0 Spirit")) &&
    g3pSba1.waitingTriggers.size == 1
  let blkSnap := gBlkLki1.snapshot (gBlkLki1.object! blkC)
  let blkReconstructed := Game.damageSourceObjectFromLki blkSnap
  let blockingIdsLkiOk : Bool :=
    blkSnap.blockingIds == #[atkA, atkB] &&
    blkReconstructed.status.blocking == #[atkA, atkB]
  mustHold "6c.twoHgAllOk" twoHgAllOk &&
  mustHold "6d.sbaSimultaneousOk" sbaSimultaneousOk &&
  mustHold "6e.blockingIdsLkiOk" blockingIdsLkiOk

#guard
  mustHold "6.replay" ([gPhOut, gPhIn, gSg1, gTwoDraw, g2hStart, g2hSeat1, g2hSeat2, g2hLost4, g2hPsnSpill, g2hProlif1, g3pSba1, gBlkLki1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G19

end Phase23EventAlignment

end Mtg.Engine.EventTests
