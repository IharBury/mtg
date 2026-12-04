import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 3: `expirePlayPermissions` uses `.turnBased .cleanupClear` when a turn
ends (CR 514.2) and `.turnBased .expireAtStepBegin` when a left player's next
turn would begin (CR 611.2a / 800.4m); Kang's extra-turn `.powerUpsForbiddenThisTurn`
is created under the delayed `.oneShotEffect` cause allocated when `.extraTurn`
resolved (CR 500.7 / 611.2a) and expires under `.turnBased .cleanupClear`
(CR 514.2); `createTreasureTokens` from combat damage to a player or planeswalker
records `ZoneEvent.created` under `.turnBased (.dealCombatDamage false)` (CR 510.2);
`clearCombat` runs at end of combat (`advanceStep`, CR 511.3) while `beginStep .cleanup`
does not emit `removedFromCombat`; multi-permanent `phaseOut` instructions share
one `.oneShotEffect` cause (CR 610.1); and multiple `eaglesAreComing` delays
before the next upkeep keep each batch's delayed `.oneShotEffect` cause (CR 603.7). -/
namespace Part0G40

private def g0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)

private def b := (g0.battlefield.filter (·.name == bear.name))[0]!

private def h := (g0.battlefield.filter (·.name == hero.name))[0]!

#guard
  -- 1. expirePlayPermissions: .cleanupClear at end of turn vs. .expireAtStepBegin in expireUntilNextTurnEffects
  let gPermTurnEnd :=
    (quiet (g0.createEffect (.playPermission b.id { player := me } 1))).startNextTurn
  let gPermNextTurn :=
    (quiet (g0.createEffect (.playPermission b.id { player := opp } 1))).expireUntilNextTurnEffects opp
  -- 2. Kang's extra turn: delayed .oneShotEffect cause on creation, .cleanupClear on expiry
  let effBeforeExtra := g0.nextEffectId
  let gExtraQueued :=
    g0.applyAbilityEffect me { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[] (some h.id)
  let storedExtraCause? : Option EventCause :=
    gExtraQueued.events.findSome? (fun e =>
      match e.change with
      | .rules (.turn (.extraTurnAdded _ _ _)) => e.cause?
      | _ => none)
  let gExtraStarted := gExtraQueued.startNextTurn
  let gExtraClearedEot := (quiet gExtraStarted).clearEOT
  let gExtraEndedTurn := (quiet gExtraStarted).startNextTurn
  -- 3. Combat-damage Treasure triggers (1 Treasure to player vs Reaver Cleaver `that many` to planeswalker)
  let pwDef : CardDef :=
    { name := "Target PW"
      types := #[.planeswalker]
      loyalty := some 5 }
  let cleaver3Def : CardDef :=
    { name := "Target Cleaver"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedGetsTrampleAndCombatTreasures 1 1] }
  let gTreasPlayer :=
    let g := (g0.markAttacking b.id).createEffect (.combatDamageCreatesTreasureUntilEot b.id)
    let g := g.record (GameEvent.rules g.turnNumber
      (.combat (.damageAssigned false true #[{ source := b.id, toPlayer := 2 }]))
      (.turnBased (.assignCombatDamage false)))
    (((quiet g).dealAssignedCombatDamage).receivePriority me).resolveTop
  let gTreasPw :=
    let g := addPermanent (addPermanent g0 pwDef opp opp) cleaver3Def me me
    let pw := (g.battlefield.filter (·.name == "Target PW"))[0]!
    let clv := (g.battlefield.filter (·.name == "Target Cleaver"))[0]!
    let g := (g.attachSourceTo clv (g.object! b.id)).markAttacking b.id (some (.planeswalker pw.id))
    let g := g.record (GameEvent.rules g.turnNumber
      (.combat (.damageAssigned false true #[{ source := b.id, toPlayer := 2 }]))
      (.turnBased (.assignCombatDamage false)))
    (((quiet g).dealAssignedCombatDamage).receivePriority me).resolveTop
  -- 4. clearCombat: .removeFromCombatAtEndOfCombat in advanceStep from .endOfCombat, none in beginStep .cleanup
  let gEndCombat :=
    (quiet ((g0.record (GameEvent.stepBegan g0.turnNumber .endOfCombat g0.activePlayer)).markAttacking b.id)).advanceStep
  let gCleanupCombat :=
    (quiet (g0.markAttacking b.id)).beginStep .cleanup
  gPermTurnEnd.events.any (fun e =>
    match e.change with
    | .rules (.continuousEffect (.expired ..)) =>
      e.cause? == some (EventCause.turnBased .cleanupClear)
    | _ => false) &&
  gPermNextTurn.events.any (fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) =>
        e.cause? == some (EventCause.turnBased .expireAtStepBegin)
      | _ => false) &&
  storedExtraCause? == some (EventCause.oneShotEffect (some ⟨effBeforeExtra⟩) (some h.id) (some me)) &&
  gExtraStarted.events.any (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created _ (.gameRule .powerUpsForbidden .untilEndOfTurn))) =>
        e.cause? == storedExtraCause?
      | _ => false) &&
  gExtraClearedEot.events.any (fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) =>
        e.cause? == some (EventCause.turnBased .cleanupClear)
      | _ => false) &&
  gExtraEndedTurn.events.any (fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) =>
        e.cause? == some (EventCause.turnBased .cleanupClear)
      | _ => false) &&
  (gTreasPlayer.battlefield.filter (·.name == "Treasure")).size == 1 &&
  gTreasPlayer.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.created o p)), some (.oneShotEffect (some _) (some src) (some ctrl)) =>
        o.name == "Treasure" && p == me && src == b.id && ctrl == me
      | _, _ => false) &&
  (gTreasPw.battlefield.filter (·.name == "Treasure")).size == 2 &&
  gTreasPw.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.created o p)), some (.oneShotEffect (some _) (some src) (some ctrl)) =>
        o.name == "Treasure" && p == me && src == b.id && ctrl == me
      | _, _ => false) &&
  gEndCombat.events.any (fun e =>
      match e.change with
      | .rules (.combat (.removedFromCombat o)) =>
        o.id == some b.id && e.cause? == some (EventCause.turnBased .removeFromCombatAtEndOfCombat)
      | _ => false) &&
  !gCleanupCombat.events.any (fun e =>
      match e.change with
      | .rules (.combat (.removedFromCombat _)) => true
      | _ => false)

#guard
  -- 5. Multi-permanent phaseOut shares a single .oneShotEffect id
  let gKickedPhase :=
    (quiet g0).applyUnified me { Effect.phaseOutKicker with targets := .player } #[Target.player me]
      (kicked := true) (sourceId := some h.id)
  let kickedPhaseCauses :=
    gKickedPhase.events.filterMap (fun e =>
      match e.change with
      | .rules (.permanent (.phasedOut _ false)) => e.cause?
      | _ => none)
  -- 6. Two theEaglesAreComing resolutions keep distinct delayed causes
  let gEagles1 := g0.applyEffect me theEaglesAreComing.spellEffect.get! #[.permanent b.id]
  let gEagles2 := gEagles1.applyEffect me theEaglesAreComing.spellEffect.get! #[.permanent h.id]
  let causeEagles1 := gEagles2.delayedTriggers[0]!.cause
  let causeEagles2 := gEagles2.delayedTriggers[1]!.cause
  let gEaglesUpkeep :=
    (mustApply ((quiet gEagles2).beginStep .upkeep) me (.stackTriggers #[0, 1])).resolveTop.resolveTop
  kickedPhaseCauses.size == 2 &&
  kickedPhaseCauses[0]! == kickedPhaseCauses[1]! &&
  causeEagles1 != causeEagles2 &&
  gEaglesUpkeep.events.any (fun e =>
      match e.change with
      | .rules (.zone (.created o p)) =>
        o.name == "Bird Soldier" && p == me && e.cause? == some causeEagles1
      | _ => false) &&
  gEaglesUpkeep.events.any (fun e =>
      match e.change with
      | .rules (.zone (.created o p)) =>
        o.name == "Bird Soldier" && p == me && e.cause? == some causeEagles2
      | _ => false)

end Part0G40


/- Phase 3: `createEffect` and `createEffects` inside a resolving context
allocate a distinct `.oneShotEffect` `EffectId` before assigning each continuous
effect's `EffectId` (CR 610.1 / 611.2a), and `createEffects` shares that one-shot
cause across all effects in the batch; `.exileThenReturnNextEnd` and
`.exileThenReturnYouControl` share one `.oneShotEffect` cause across both targets
(and their returns); `.syntheticDestiny` / `.sunfall` exile all affected
creatures under the single instruction cause (sharing the delayed reveal cause
for `.syntheticDestiny`, CR 603.7 / 610.3), while `.sunfall` incubates with
enters-with +1/+1 counters on `ZoneEvent.created` (without firing creature-only
`.youPutPlusOne` triggers on the noncreature Incubator token) and creates an
Incubator token with `otherFace` that transforms into a 0/0 Phyrexian via
`PermanentEvent.transformed`; `.massPolymorph` uses one shared `exileCause` for
battlefield exiles and one distinct shared `revealCause` across `revealUntil`,
`putHits`, and `restBottom`; and `.venserPerm` shares one cause across both token
creations, both haste continuous effects, and both delayed end-step sacrifices. -/
namespace Part0G41

private def g0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)

private def b := (g0.battlefield.filter (·.name == bear.name))[0]!

private def h := (g0.battlefield.filter (·.name == hero.name))[0]!

private def srcCard : CardDef :=
  { name := "Source Artifact"
    types := #[.artifact]
    triggeredAbilities := #[TriggeredAbility.resourcePlusOneCreateInsectOnce] }

private def gWithSrc := quiet (addPermanent g0 srcCard me me)

private def s := (gWithSrc.battlefield.filter (·.name == "Source Artifact"))[0]!

private def gSunfall :=
  (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
    g.applyEffect me sunfall.spellEffect.get! #[] (sourceId := some s.id))

private def sunfallInc := (gSunfall.battlefield.filter (·.name == "Incubator"))[0]!

private def gSunfallTransformed :=
  (quiet gSunfall).withResolvingContext (some sunfallInc.id) me (fun g =>
    g.applyAbilityEffect me { body := .permanent (.transform .this) } #[] (some sunfallInc.id))

private def sunfallIncAfter := gSunfallTransformed.object! sunfallInc.id

-- 6. .jhoira shares one cause across revealUntil, putHits, loseLife, and the
--    deferred RandomRequest.orderInto library return when 2+ cards remain
private def relicDef : CardDef :=
  { name := "Historic Relic"
    types := #[.artifact]
    manaCost := ManaCost.ofGeneric 2 }

private def gJhoiraSetup :=
  let g := addPermanent gWithSrc relicDef me me
  let r := (g.battlefield.filter (·.name == "Historic Relic"))[0]!
  let g := (g.move r.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move b.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move h.id (.library me) none (libraryPosition := some .top)).1
  quiet g

private def gJhoiraPending :=
  gJhoiraSetup.withResolvingContext (some s.id) me (fun g =>
    g.applyAbilityEffect me { jhoiraWeatherlightCorsair.triggeredAbilities[0]!.effect with targets := .none } #[Target.player me] (some s.id))

private def gJhoiraDone :=
  match gJhoiraPending.supplyOrder #[] with
  | .ok g' => g'
  | .error _ => gJhoiraPending

private def jhoiraMoveCauses :=
  gJhoiraDone.events.filterMap (fun e =>
    match e.change with
    | .rules (.zone (.moved ..)) => e.cause?
    | _ => none)

#guard
  -- 1. createEffect / createEffects inside resolving context: distinct one-shot vs. continuous EffectIds
  let eff0 := g0.nextEffectId
  let gEffBatch :=
    (quiet g0).withResolvingContext (some h.id) me (fun g =>
      g.createEffects #[.protectionFromEverything me, .lifeCantChange me])
  let createdIds := (GameEvent.createdEffectsWithId gEffBatch.events).map Prod.fst
  let oneShotIds :=
    gEffBatch.events.filterMap (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created ..)) => e.cause?.bind EventCause.oneShotEffectId?
      | _ => none)
  -- 2. .exileThenReturnNextEnd and .exileThenReturnYouControl on two targets
  let twoTargets := #[Target.permanent b.id, Target.permanent h.id]
  let gNextEnd :=
    (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
      g.applyUnifiedAbility me Effect.exileThenReturnNextEnd twoTargets
        (sourceId := some s.id))
  let nextEndExileCauses :=
    gNextEnd.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  let gBlinkTwo :=
    (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
      g.applyEffect me Effect.exileThenReturnYouControl twoTargets
        (sourceId := some s.id))
  let blinkMoveCauses :=
    gBlinkTwo.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 3. .syntheticDestiny and .sunfall share one cause across all exiled creatures,
  --    and .sunfall records enters-with +1/+1 counters on ZoneEvent.created without
  --    firing creature-only .youPutPlusOne on the noncreature Incubator, and
  --    transforms via otherFace without EngineChange.object (.printed _)
  let gSynth :=
    (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
      g.applyEffect me syntheticDestiny.spellEffect.get! #[] (sourceId := some s.id))
  let synthStoredCause := gSynth.delayedTriggers[0]!.cause
  let synthExileCauses :=
    gSynth.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  let sunfallExileCauses :=
    gSunfall.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  let sunfallCreated? :=
    gSunfall.events.findSome? (fun e =>
      match e with
      | .rules _ (.zone (.created o p)) c _ =>
        if o.name == "Incubator" && p == me then some (o, c) else none
      | _ => none)
  oneShotIds == #[⟨eff0⟩, ⟨eff0⟩] &&
  createdIds == #[⟨eff0 + 1⟩, ⟨eff0 + 2⟩] &&
  nextEndExileCauses.size == 2 &&
  nextEndExileCauses[0]! == nextEndExileCauses[1]! &&
  gNextEnd.delayedTriggers.size == 2 &&
  gNextEnd.delayedTriggers[0]!.cause == nextEndExileCauses[0]! &&
  gNextEnd.delayedTriggers[1]!.cause == nextEndExileCauses[0]! &&
  blinkMoveCauses.size == 4 &&
  blinkMoveCauses.all (· == blinkMoveCauses[0]!) &&
  synthExileCauses.size == 2 &&
  synthExileCauses.all (· == synthStoredCause) &&
  sunfallExileCauses.size == 2 &&
  sunfallExileCauses[0]! == sunfallExileCauses[1]! &&
  (match sunfallCreated? with
     | some (o, incCause) =>
       o.counters == #[(.plusOnePlusOne, 2)] &&
         incCause != sunfallExileCauses[0]! &&
         !gSunfall.events.any (fun e =>
           match e.change with
           | .rules (.permanent (.counters ..)) => true
           | _ => false)
     | none => false) &&
  gSunfall.waitingTriggers.isEmpty &&
  sunfallIncAfter.status.transformed

#guard
  -- 4. .massPolymorph shares one exileCause for battlefield exiles and one distinct
  --    revealCause across revealUntil, putHits, and restBottom
  let gMassPoly :=
    (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
      g.applyEffect me massPolymorph.spellEffect.get! #[] (sourceId := some s.id))
  let polyBfExiles :=
    gMassPoly.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  let polyRevealMoves :=
    gMassPoly.events.filterMap (fun e =>
      match e.change with
      | .rules (.player (.revealed ..))
      | .rules (.zone (.moved _ _ (.library _) .battlefield ..))
      | .rules (.zone (.moved _ _ (.library _) (.library _) ..)) => e.cause?
      | _ => none)
  let polyRestMoves :=
    gMassPoly.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library _) (.library _) ..)) => e.cause?
      | _ => none)
  -- 5. .venserPerm shares one cause across both token creations, both haste effects,
  --    and both delayed end-step sacrifices
  let gVenser :=
    (quiet gWithSrc).withResolvingContext (some s.id) me (fun g =>
      g.applyAbilityEffect me { venserFerventForger.triggeredAbilities[0]!.modeEffects[1]! with targets := .none } #[Target.permanent b.id] (some s.id))
  let venserCreateCauses :=
    gVenser.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.created ..)) => e.cause?
      | _ => none)
  let venserEffectCauses :=
    gVenser.events.filterMap (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created ..)) => e.cause?
      | _ => none)
  let jhoiraPendingOk :=
    match gJhoiraPending.pending with
    | .resolveRandom (.orderInto ids (.library p) (some _)) => p == me && ids.size == 2
    | _ => false
  sunfallIncAfter.name == "Phyrexian Token" &&
  sunfallIncAfter.printed.power == some (.fixed 0) &&
  sunfallIncAfter.printed.toughness == some (.fixed 0) &&
  sunfallIncAfter.status.plusOnePlusOne == 2 &&
  polyBfExiles.size == 2 &&
  polyBfExiles[0]! == polyBfExiles[1]! &&
  polyRestMoves.isEmpty &&
  polyRevealMoves.size == 3 &&
  polyRevealMoves.all (· == polyRevealMoves[0]!) &&
  polyRevealMoves[0]! != polyBfExiles[0]! &&
  venserCreateCauses.size == 2 &&
  venserEffectCauses.size == 2 &&
  gVenser.delayedTriggers.size == 2 &&
  venserCreateCauses.all (· == venserCreateCauses[0]!) &&
  venserEffectCauses.all (· == venserCreateCauses[0]!) &&
  gVenser.delayedTriggers.all (fun dt => dt.cause == venserCreateCauses[0]!) &&
  jhoiraPendingOk &&
  jhoiraMoveCauses.size == 3

#guard
  let jhoiraRestCauses :=
    gJhoiraDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library _) (.library _) ..)) => e.cause?
      | _ => none)
  let jhoiraLifeCauses :=
    gJhoiraDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.life (.lost _ 2 ..)) => e.cause?
      | _ => none)
  jhoiraRestCauses.size == 2 &&
  jhoiraLifeCauses.size == 1 &&
  jhoiraMoveCauses.all (· == jhoiraMoveCauses[0]!) &&
  jhoiraLifeCauses[0]! == jhoiraMoveCauses[0]!

end Part0G41


/- Phase 3: `applyRevealLibrary` (`untilSaga` / `untilCreature` / `resolveRandomCreatureReveal`),
`resolveCascade`, `applyExile` (`.landsYouControl .forLater .lands`, `.nextEndStep`,
`.playUntilNextTurn`, and `.playThisTurn`), `resolveExileTopPlayUntilEndOfNextTurn`,
and `exileTopForPlay` each share one `.oneShotEffect` `EventCause` across all
moves, play-permission `effectCreated` events, and bottom-of-library returns
produced by the single one-shot instruction (CR 610.1 / 701.18 / 702.85a). -/
#guard
  let landDef : CardDef := { name := "Event Forest", types := #[.land], subtypes := #[.forest] }
  let g0 := addPermanent (addPermanent miniAfterDraw landDef me me) landDef me me
  let lands := g0.battlefield.filter (·.name == "Event Forest")
  let l1 := lands[0]!
  let l2 := lands[1]!
  let g0 := addPermanent (addPermanent g0 bear me me) hero me me
  let b := (g0.battlefield.filter (·.name == bear.name))[0]!
  let h := (g0.battlefield.filter (·.name == hero.name))[0]!
  -- 1. Exiling multiple lands you control shares one cause across all exiled lands
  let gLands :=
    (quiet g0).applyAbilityEffect me
      { targets := (.single {
          domain := .object .battlefield (.all #[.hasType .land, .controlledBy .you])
          count := .upTo 3 })
        body := Instruction.exile .allTargets { linkToSource := true } }
      #[Target.permanent l1.id, Target.permanent l2.id] (some b.id)
  let landExileCauses :=
    gLands.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  -- 2. Exiling multiple permanents until next end step shares one cause
  let gNextEndTrig :=
    (quiet g0).applyAbilityEffect me
      { targets := (.single { domain := .object .battlefield .anyObject, count := .upTo 2 })
        body := Instruction.exile .allTargets { delayedReturn? := some (.atNextEndStep false .owner) } }
      #[Target.permanent b.id, Target.permanent h.id] (some b.id)
  let nextEndTrigCauses :=
    gNextEndTrig.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  -- 3. Impulse exile until next turn / this turn shares cause between
  --    `ZoneEvent.moved` and `effectCreated (.playPermission ...)`
  let gPlayNext :=
    (quiet g0).applyAbilityEffect me
      { body := Instruction.exile (.topOfLibrary .you (.const 1)) {
          grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } } }
      #[] (some b.id)
  let playNextMoveCauses :=
    gPlayNext.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library _) .exile ..)) => e.cause?
      | _ => none)
  let playNextEffCauses :=
    gPlayNext.events.filterMap (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created ..)) => e.cause?
      | _ => none)
  let gPlayThis :=
    (quiet g0).applyAbilityEffect me
      { body := Instruction.exile (.topOfLibrary .you (.const 1)) {
          grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } } }
      #[] (some b.id)
  let playThisMoveCauses :=
    gPlayThis.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library _) .exile ..)) => e.cause?
      | _ => none)
  let playThisEffCauses :=
    gPlayThis.events.filterMap (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created ..)) => e.cause?
      | _ => none)
  -- 4. Reveal-until-creature shares one cause across putting the creature onto
  --    the battlefield and putting the rest on the bottom of the library
  let gRevSetup :=
    let g := (g0.move b.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l1.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let gRevPending :=
    gRevSetup.applyTriggeredAbility me (.onEnter Effect.triggerRevealUntilCreature) (some h.id)
  let gRevDone :=
    match (gRevPending.change .popContinuationFrame).supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gRevPending
  let revMoveCauses :=
    gRevDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 5. `resolveCascade` + `.mayCastCascade` `.decline` shares one cause across
  --    exiling from library and returning the exiled cards to the bottom
  let gCascPending := gRevSetup.resolveCascade me 3
  let gCascChoice :=
    match gCascPending.answerResolutionChoice me .decline with
    | .ok g' => g'
    | .error _ => gCascPending
  let gCascDone :=
    match (gCascChoice.change .popContinuationFrame).supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gCascChoice
  let cascMoveCauses :=
    gCascDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  landExileCauses.size == 2 &&
    landExileCauses[0]! == landExileCauses[1]! &&
    nextEndTrigCauses.size == 2 &&
    nextEndTrigCauses[0]! == nextEndTrigCauses[1]! &&
    gNextEndTrig.delayedTriggers.size == 2 &&
    gNextEndTrig.delayedTriggers.all (fun dt => dt.cause == nextEndTrigCauses[0]!) &&
    playNextMoveCauses.size == 1 &&
    playNextEffCauses.size == 1 &&
    playNextMoveCauses[0]! == playNextEffCauses[0]! &&
    playThisMoveCauses.size == 1 &&
    playThisEffCauses.size == 1 &&
    playThisMoveCauses[0]! == playThisEffCauses[0]! &&
    revMoveCauses.size == 3 &&
    revMoveCauses.all (· == revMoveCauses[0]!) &&
    cascMoveCauses.size == 6 &&
    cascMoveCauses.all (· == cascMoveCauses[0]!)

/- Phase 3: `.mayRevealToHand` (`anyOrder := true`) + `.orderLibraryBottom`,
`.nickFuryPut` + `.nickFuryMayTransform` `.accept`,
`grimaExileUntilInstantOrSorcery` (`castTheCard := true`),
generic `.inspectLibrary` (`.revealUntil`), and
`exileTopPlayIfYouControlSubtype` each share a single `.oneShotEffect` cause
across all constituent moves, transforms, and continuous-effect creations
(CR 608.2c / 610.1 / 701.18 / 701.27a). -/
namespace Part0G43

private def landDef : CardDef :=
  { name := "Test Plains", types := #[.land], subtypes := #[.plains] }

private def shockDef : CardDef :=
  { name := "Test Shock", manaCost := ManaCost.ofGeneric 2, types := #[.instant] }

private def g0 :=
  quiet (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
    landDef me me) landDef me me)

private def bs := g0.battlefield.filter (·.name == bear.name)

private def hs := g0.battlefield.filter (·.name == hero.name)

private def ls := g0.battlefield.filter (·.name == "Test Plains")

private def b := bs[0]!

private def h := hs[0]!

private def l1 := ls[0]!

private def l2 := ls[1]!

private def gLibSetup :=
  let g := (g0.move b.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l1.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
  quiet g

-- 3. `exileUntilInstantOrSorceryLoop` with `castTheCard := true`
private def gGrima0 :=
  insertObject g0 shockDef me (.library me)

private def gGrimaSetup :=
  let g := (gGrima0.move l1.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
  quiet g

-- 6. `exileHandDrawPlayUntilNext` shares one cause across hand exiles, play permissions, and draws
private def handSize := (gLibSetup.player me).hand.size

private def lifelinkHero : CardDef :=
  { hero with name := "Lifelink Hero", keywords := #[Keyword.lifelink] }

private def gDmgSetup0 := addPermanent (addPermanent g0 lifelinkHero me me) bear opp opp

private def lh := (gDmgSetup0.battlefield.filter (·.name == "Lifelink Hero"))[0]!

private def gDmgSetup := quiet gDmgSetup0

private def gNivRaw0 := gDmgSetup.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2)

private def gNivRaw := mustApply gNivRaw0 me .accept

private def nivRawCauses :=
  gNivRaw.events.filterMap (fun e =>
    match e.change with
    | .rules _ => e.cause?
    | _ => none)

private def gSkrelvRes :=
  gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
    g.applyAbilityEffect me skrelvsHive.triggeredAbilities[0]!.effect #[] (some lh.id))

private def skrelvResCauses :=
  gSkrelvRes.events.filterMap (fun e =>
    match e.change with
    | .rules _ => e.cause?
    | _ => none)

private def isClassifiedNonOneShot (c : EventCause) : Bool :=
  c.oneShotEffectId?.isNone &&
    match c with
    | .oneShotEffect none _ _ => false
    | _ => true

#guard
  let dfcHero : CardDef :=
    { hero with
      name := "Front Hero"
      otherFace := some { bear with name := "Back Bear" } }
  -- 1. `.mayRevealToHand` (`anyOrder := true`) + `.orderLibraryBottom`
  let gMayRev0 :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me
        { body := .player (.inspectLibrary {
            source := .topCards .you (.const 3) false
            action := .takeMatching .anyObject (.upTo (.const 1)) (.hand .controller) {} true false
            rest := .bottomAnyOrder }) }
        #[] (some h.id))
  let looked3 := gLibSetup.scryLookedIds me 3
  let picked := looked3[0]!
  let rest2 := looked3.filter (· != picked)
  let gMayRev1 :=
    match gMayRev0.answerResolutionChoice me (.objects #[picked]) with
    | .ok g' => g'
    | .error _ => gMayRev0
  let gMayRevDone :=
    match gMayRev1.answerResolutionChoice me (.objects rest2.reverse) with
    | .ok g' => g'
    | .error _ => gMayRev1
  let mayRevCauses :=
    gMayRevDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 2. `.nickFuryPut` + `.nickFuryMayTransform` `.accept`
  let gNick0 := addPermanent g0 dfcHero me me
  let dfcObj := (gNick0.battlefield.filter (·.name == "Front Hero"))[0]!
  let gNickSetup :=
    let g := (gNick0.move l1.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move dfcObj.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let dfcLibId := (gNickSetup.player me).library.back!
  let gNick1 :=
    gNickSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me
        { body := .player (.inspectLibrary {
            source := .topCards .you (.const 3) false
            action := .takeMatching (.hasSubtype (.literal .hero)) (.upTo (.const 1))
              (.battlefield .controller) { mayTransformOnEnter := true } false false
            rest := .bottomRandom }) }
        #[] (some h.id))
  let gNick2 :=
    match gNick1.answerResolutionChoice me (.objects #[dfcLibId]) with
    | .ok g' => g'
    | .error _ => gNick1
  let gNick3 :=
    match gNick2.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gNick2
  let gNickDone :=
    match gNick3.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gNick3
  let nickCauses :=
    gNickDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.permanent (.transformed ..)) => e.cause?
      | _ => none)
  mayRevCauses.size == 3 &&
  mayRevCauses.all (· == mayRevCauses[0]!) &&
  nickCauses.size == 4 &&
  nickCauses.all (· == nickCauses[0]!)

#guard
  let gGrimaPending :=
    gGrimaSetup.withResolvingContext (some h.id) me (fun g =>
      let (g, c) := g.allocDelayedCause (some me)
      g.exileUntilInstantOrSorceryLoop me me (cause := some c))
  let gGrimaDeclined :=
    match gGrimaPending.answerResolutionChoice me .decline with
    | .ok g' => g'
    | .error _ => gGrimaPending
  let gGrimaDone :=
    match gGrimaDeclined.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gGrimaDeclined
  let grimaCauses :=
    gGrimaDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 4. Generic `inspectLibrary` (`.revealUntil` onto battlefield, rest on bottom random)
  let gTrigRevPending :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me (TriggeredAbility.ofPattern .thisEnters
        (.player (.inspectLibrary {
          source := .revealUntil .you (.hasType .creature) (.const 1)
          action := .moveAll (.battlefield .controller) {}
          rest := .bottomRandom
        }))) (some h.id))
  let gTrigRevDone :=
    match gTrigRevPending.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gTrigRevPending
  let trigRevCauses :=
    gTrigRevDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 5. `Effect.exileTopPlayIfYouControlSubtype` while resolving
  let gExTop :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me (Effect.exileTopPlayIfYouControlSubtype 2 "Hero") #[] (sourceId := some h.id))
  let exTopCauses :=
    gExTop.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.continuousEffect (.created _ (.permission _ (.playFromExile ..) _))) => e.cause?
      | _ => none)
  let gHex :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me Effect.exileHandDrawPlayUntilNext #[] (some h.id))
  let hexCauses :=
    gHex.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.continuousEffect (.created _ (.permission _ (.playFromExile ..) _))) => e.cause?
      | _ => none)
  -- 7. `.identityEcho` uses one cause for the exile and a distinct shared cause for the reveal/put/bottom
  let gEchoPending :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me identityEcho.activatedAbilities[0]!.effect #[.permanent h.id] (some h.id))
  let gEchoDone :=
    match gEchoPending.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gEchoPending
  let echoMoveCauses :=
    gEchoDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  grimaCauses.size == 6 &&
  grimaCauses.all (· == grimaCauses[0]!) &&
  trigRevCauses.size == 3 &&
  trigRevCauses.all (· == trigRevCauses[0]!) &&
  exTopCauses.size == 4 &&
  exTopCauses.all (· == exTopCauses[0]!) &&
  handSize > 0 &&
  hexCauses.size == handSize * 3 &&
  hexCauses.all (· == hexCauses[0]!) &&
  echoMoveCauses.size == 4 &&
  echoMoveCauses[0]! != echoMoveCauses[1]! &&
  echoMoveCauses[1]! == echoMoveCauses[2]! &&
  echoMoveCauses[2]! == echoMoveCauses[3]!

#guard
  -- 8. `millThenChooseForHand` shares one cause across the mill and deferred `.chooseCards` `.toHand`,
  --    and only offers cards actually milled from the library even when `n` exceeds `library.size`
  let gShortLib :=
    let g := emptyLibrary g0 me
    let (g, gyLandId) := g.move l1.id (.graveyard me) none
    let g := (g.move b.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    (quiet g, gyLandId)
  let preExistingGyLand := gShortLib.2
  let gMillChoose0 :=
    gShortLib.1.withResolvingContext (some h.id) me (fun g =>
      g.millThenChooseForHand me 4 (fun o => o.printed.isLand) 2 false)
  let offeredIds :=
    match gMillChoose0.pending with
    | .resolutionChoice _ (.chooseObjects { candidates := ids, .. }) => ids
    | _ => #[]
  let gMillChooseDone :=
    match gMillChoose0.answerResolutionChoice me (.objects offeredIds) with
    | .ok g' => g'
    | .error _ => gMillChoose0
  let millChooseCauses :=
    gMillChooseDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 9. `draw` and `mill` outside a resolving context record classified non-one-shot causes without
  --    bumping `nextEffectId`, while `drawThenLoseLife`, `drawEqualToughnessThenPutCreatures`,
  --    `.twoPlayersDraw`, `millCollected` / `.milledSubtype`, and Palantir `.decline`
  --    share one `.oneShotEffect` cause across each instruction
  let gRawDraw := gLibSetup.draw me 2
  let rawDrawCauses :=
    gRawDraw.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gRawMill := gLibSetup.mill me 2
  let rawMillCauses :=
    gRawMill.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gDrawLose :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me nightsWhisper.spellEffect.get! #[] (sourceId := some h.id))
  let drawLoseCauses :=
    gDrawLose.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.life (.lost ..)) => e.cause?
      | _ => none)
  let gLastMarchSetup :=
    let g := (g0.move l1.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move b.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let gLastMarch0 :=
    gLastMarchSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me Effect.drawEqualToughnessThenPutCreatures #[] (sourceId := some h.id))
  let lastMarchOffered :=
    match gLastMarch0.pending with
    | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .creaturesToBattlefield, .. }) => ids
    | _ => #[]
  let gLastMarchDone :=
    match gLastMarch0.answerResolutionChoice me (.objects lastMarchOffered) with
    | .ok g' => g'
    | .error _ => gLastMarch0
  let lastMarchCauses :=
    gLastMarchDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  offeredIds.size == 1 &&
  !offeredIds.contains preExistingGyLand &&
  millChooseCauses.size == 3 &&
  millChooseCauses.all (· == millChooseCauses[0]!) &&
  rawDrawCauses.size == 2 &&
  rawDrawCauses.all isClassifiedNonOneShot &&
  gRawDraw.nextEffectId == gLibSetup.nextEffectId &&
  rawMillCauses.size == 2 &&
  rawMillCauses.all isClassifiedNonOneShot &&
  gRawMill.nextEffectId == gLibSetup.nextEffectId &&
  drawLoseCauses.size == 3 &&
  drawLoseCauses.all (· == drawLoseCauses[0]!) &&
  (match drawLoseCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  !lastMarchOffered.isEmpty &&
  lastMarchCauses.size >= 3 &&
  lastMarchCauses.all (· == lastMarchCauses[0]!)

#guard
  let gTwoDraw :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me Effect.twoPlayersDraw #[Target.player me, Target.player opp] (sourceId := some h.id))
  let twoDrawCauses :=
    gTwoDraw.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gMillSubtype :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me (.onEnterMillThenSubtypeToHand 3 "Bear") (some h.id) #[] #[] none none "This creature")
  let millSubtypeCauses :=
    gMillSubtype.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gPalantirPre :=
    (gGrimaSetup.recordPutCounters h.id .influence 2).withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me .onYourEndStepPalantir (some h.id) #[.player opp])
  let palLib := (gPalantirPre.player me).library
  let palTop2 := #[palLib[palLib.size - 1]!, palLib[palLib.size - 2]!]
  let gPalantir0 := quiet (mustApply gPalantirPre me (.scry palTop2 #[]))
  let gPalantirDone :=
    match gPalantir0.answerResolutionChoice opp .decline with
    | .ok g' => g'
    | .error _ => gPalantir0
  let palantirCauses :=
    gPalantirDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.life (.lost ..)) => e.cause?
      | _ => none)
  let balinAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisEnters Effect.triggerDiscardHandDrawDamageIfStory.body
  let gBalinRes0 :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me balinAb (some h.id))
  let gBalinRes :=
    match gBalinRes0.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gBalinRes0
  let balinResCauses :=
    gBalinRes.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let armorInstr : Instruction :=
    .optional .you none (.seq #[Instruction.drawFixed 1, Instruction.drawFixed 1 .opponents]) .noop
  let gArmorEmpty0 :=
    (emptyLibrary gLibSetup me).withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me { body := armorInstr } #[] (some h.id))
  let gArmorEmptyDone :=
    match gArmorEmpty0.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gArmorEmpty0
  let armorEmptyMoves :=
    gArmorEmptyDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  twoDrawCauses.size == 2 &&
  twoDrawCauses[0]! == twoDrawCauses[1]! &&
  millSubtypeCauses.size == 4 &&
  millSubtypeCauses.all (· == millSubtypeCauses[0]!) &&
  palantirCauses.size == 4 &&
  palantirCauses.all (· == palantirCauses[0]!) &&
  balinResCauses.size == handSize * 2 &&
  (balinResCauses.extract 0 handSize).all (· == balinResCauses[0]!) &&
  (balinResCauses.extract handSize (handSize * 2)).all (· == balinResCauses[handSize]!) &&
  balinResCauses[0]! != balinResCauses[handSize]! &&
  armorEmptyMoves.isEmpty &&
  gArmorEmptyDone.drewFromEmpty me

#guard
  let oppBear := (gDmgSetup0.battlefield.filter (fun o => o.name == bear.name && gDmgSetup0.controlledBy o opp))[0]!
  let gDmgPermRaw := gDmgSetup.dealDamageFrom lh.name oppBear 1 (source := some lh)
  let dmgPermRawCauses :=
    gDmgPermRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPermRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.dealDamageFrom lh.name oppBear 1 (source := some lh))
  let dmgPermResCauses :=
    gDmgPermRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPlayerRaw := gDmgSetup.dealDamageToPlayer opp 2 (source := some lh)
  let dmgPlayerRawCauses :=
    gDmgPlayerRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPlayerRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.dealDamageToPlayer opp 2 (source := some lh))
  let dmgPlayerResCauses :=
    gDmgPlayerRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gSweepRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyTriggeredAbility me
        (TriggeredAbility.mkTrigger .thisEnters {
          body := Instruction.dealDamageFixed
            (.both (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .dragon))])) .opponents) 1
        }) (some lh.id))
  let sweepResCauses :=
    gSweepRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  dmgPermRawCauses.size == 3 &&
  dmgPermRawCauses.all isClassifiedNonOneShot &&
  gDmgPermRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dmgPermResCauses.size == 3 &&
  dmgPermResCauses.all (· == dmgPermResCauses[0]!) &&
  (match dmgPermResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  dmgPlayerRawCauses.size == 3 &&
  dmgPlayerRawCauses.all isClassifiedNonOneShot &&
  gDmgPlayerRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dmgPlayerResCauses.size == 3 &&
  dmgPlayerResCauses.all (· == dmgPlayerResCauses[0]!) &&
  (match dmgPlayerResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  sweepResCauses.size >= 9 &&
  sweepResCauses.all (· == sweepResCauses[0]!) &&
  (match sweepResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  nivRawCauses.size == 3 &&
  nivRawCauses[0]! == .costPayment .life me none

#guard
  let gNivRes0 :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2))
  let gNivRes := mustApply gNivRes0 me .accept
  let nivResCauses :=
    gNivRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gNivLocked :=
    quiet (gDmgSetup.createEffect (.lifeCantChange me))
      |>.withResolvingContext (some lh.id) me (fun g =>
        g.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2))
  let nivLockedEvents :=
    gNivLocked.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDreadRaw := gDmgSetup.applyAbilityEffect me dreadhordeInvasion.triggeredAbilities[0]!.effect #[] (some lh.id)
  let dreadRawCauses :=
    gDreadRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDreadRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyAbilityEffect me dreadhordeInvasion.triggeredAbilities[0]!.effect #[] (some lh.id))
  let dreadResCauses :=
    gDreadRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gSkrelvRaw := gDmgSetup.applyAbilityEffect me skrelvsHive.triggeredAbilities[0]!.effect #[] (some lh.id)
  let skrelvRawCauses :=
    gSkrelvRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  isClassifiedNonOneShot nivRawCauses[1]! &&
  isClassifiedNonOneShot nivRawCauses[2]! &&
  gNivRaw.nextEffectId == gDmgSetup.nextEffectId &&
  nivResCauses.size == 3 &&
  nivResCauses[0]! == .costPayment .life me (some lh.id) &&
  nivResCauses[1]! == nivResCauses[2]! &&
  (match nivResCauses[1]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  nivLockedEvents.isEmpty &&
  dreadRawCauses.size == 3 &&
  dreadRawCauses.all isClassifiedNonOneShot &&
  gDreadRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dreadResCauses.size == 3 &&
  dreadResCauses.all (· == dreadResCauses[0]!) &&
  (match dreadResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  skrelvRawCauses.size == 2 &&
  skrelvRawCauses.all isClassifiedNonOneShot &&
  gSkrelvRaw.nextEffectId == gDmgSetup.nextEffectId &&
  skrelvResCauses.size == 2

#guard
  let gDrainPlanRaw :=
    gDmgSetup.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 2) (some lh.id)
  let drainPlanRawCauses :=
    gDrainPlanRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDrainPlanRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 2) (some lh.id))
  let drainPlanResCauses :=
    gDrainPlanRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  skrelvResCauses.all (· == skrelvResCauses[0]!) &&
  (match skrelvResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  drainPlanRawCauses.size == 3 &&
  drainPlanRawCauses.all isClassifiedNonOneShot &&
  gDrainPlanRaw.nextEffectId == gDmgSetup.nextEffectId &&
  drainPlanResCauses.size == 3 &&
  drainPlanResCauses[0]! == drainPlanResCauses[1]! &&
  drainPlanResCauses[1]! != drainPlanResCauses[2]! &&
  (match drainPlanResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false)

end Part0G43


/- `EffectId` `⟨0⟩` is a valid effect identifier (`Game.nextEffectId` starts at
`0`), while `Option EffectId := none` on `EventCause.oneShotEffect` allocates a
fresh `EffectId` when recorded. -/
#guard
  let g0 : Game := {}
  let g1 := g0.record (GameEvent.looked 1 me 1)
  let g2 := g1.record (GameEvent.looked 1 me 1)
  let g3 := g2.record (GameEvent.looked 1 me 1 (id := some ⟨0⟩))
  let ids := (GameEvent.oneShotEffectsWithId g3.events).map Prod.fst
  g0.nextEffectId == 0 &&
    g1.nextEffectId == 1 &&
    g2.nextEffectId == 2 &&
    g3.nextEffectId == 2 &&
    ids == #[⟨0⟩, ⟨1⟩, ⟨0⟩] &&
    (EventCause.oneShotEffect none none none).oneShotEffectId? == none &&
    (EventCause.oneShotEffect (some ⟨0⟩) none none).oneShotEffectId? == some ⟨0⟩

/- Phase 3 / Phase 10: every rules event in a full demo game carries a total `EventCause`. -/
#guard
  let g := Agent.play drawnHands 400
  let rulesClassified := g.events.all fun e =>
    match e with
    | .rules .. => e.cause?.isSome
    | .engine .. => e.cause?.isNone
  g.over && rulesClassified

/- Phase 4: `commitBatch` shares one `BatchId` and one minted `EffectId` across
all events in the batch, `commitBatchWithCauses` shares one `BatchId` while
preserving per-event causes, and sequential `record` / `applyEvent` calls
outside `withBatch` allocate distinct, strictly increasing `BatchId`s
(CR 603.2c / 608.2c / 704.3). -/
#guard
  let g0 := quiet miniAfterDraw
  let b0 := g0.nextBatchId
  let e0 := g0.nextEffectId
  let g1 := g0.commitBatch (.oneShotEffect none none (some me)) #[
    .life (.gained me 2),
    .life (.lost opp 2 false)]
  let rules1 := g1.events.filter (fun e => match e.change with | .rules _ => true | _ => false)
  let g2 := (quiet g1).commitBatchWithCauses #[
    (.stateBased .lethalDamage, .life (.lost me 1 false)),
    (.stateBased .zeroOrLessToughness, .life (.lost opp 1 false))]
  let rules2 := g2.events.filter (fun e => match e.change with | .rules _ => true | _ => false)
  let g3 :=
    ((quiet g2).record (GameEvent.life g2.turnNumber me 1 true (cause := testCause))).record
      (GameEvent.life g2.turnNumber me 1 true (cause := testCause))
  let rules3 := g3.events.filter (fun e => match e.change with | .rules _ => true | _ => false)
  rules1.size == 2 &&
    rules1[0]!.batch == some ⟨b0⟩ &&
    rules1[1]!.batch == some ⟨b0⟩ &&
    rules1[0]!.cause? == some (.oneShotEffect (some ⟨e0⟩) none (some me)) &&
    rules1[1]!.cause? == some (.oneShotEffect (some ⟨e0⟩) none (some me)) &&
    g1.nextBatchId == b0 + 1 &&
    g1.nextEffectId == e0 + 1 &&
    rules2.size == 2 &&
    rules2[0]!.batch == some ⟨b0 + 1⟩ &&
    rules2[1]!.batch == some ⟨b0 + 1⟩ &&
    rules2[0]!.cause? == some (.stateBased .lethalDamage) &&
    rules2[1]!.cause? == some (.stateBased .zeroOrLessToughness) &&
    g2.nextBatchId == b0 + 2 &&
    rules3.size == 2 &&
    rules3[0]!.batch == some ⟨b0 + 2⟩ &&
    rules3[1]!.batch == some ⟨b0 + 3⟩ &&
    g3.nextBatchId == b0 + 4

/- Phase 4: first-strike and regular combat damage steps commit two distinct
`BatchId`s (CR 510.4 / 702.7b), and each SBA pass commits all simultaneous
state-based actions under one `BatchId` per pass (CR 704.3). -/
#guard
  let fsKnight : CardDef :=
    { (creature "First Striker" ManaCost.empty #[.knight] 2 2) with
      keywords := #[Keyword.firstStrike] }
  let gCombat0 :=
    addPermanent (addPermanent miniAfterDraw fsKnight me me) bear me me
  let fk := (gCombat0.battlefield.filter (·.name == "First Striker"))[0]!
  let br := (gCombat0.battlefield.filter (·.name == bear.name))[0]!
  let gCombat1 :=
    quiet (gCombat0.markAttacking fk.id (some (.player opp))
      |>.markAttacking br.id (some (.player opp)))
  let gFs := gCombat1.combatDamage
  let gReg := gFs.combatDamage
  let fsEvents := gReg.events.filter (fun e =>
    match e.change with
    | .rules _ => e.cause? == some (.turnBased (.dealCombatDamage true))
    | _ => false)
  let regEvents := gReg.events.filter (fun e =>
    match e.change with
    | .rules _ => e.cause? == some (.turnBased (.dealCombatDamage false))
    | _ => false)
  let lordDef : CardDef :=
    { (creature "Bear Lord" ManaCost.empty #[.bear] 2 2) with
      staticAbilities := #[.otherCreaturesGet #[.bear] 1 1] }
  let gSba0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw lordDef me me) bear me me) hero me me
    let ld := (g.battlefield.filter (·.name == "Bear Lord"))[0]!
    let b := (g.battlefield.filter (·.name == bear.name))[0]!
    let h := (g.battlefield.filter (·.name == hero.name))[0]!
    let g := setMarkedDamage (setMarkedDamage (setMarkedDamage g ld.id 2) h.id 3) b.id 2
    quiet g
  let ldId := (gSba0.battlefield.filter (·.name == "Bear Lord"))[0]!.id
  let hId := (gSba0.battlefield.filter (·.name == hero.name))[0]!.id
  let bId := (gSba0.battlefield.filter (·.name == bear.name))[0]!.id
  let gSbaDone := gSba0.checkSBA
  let batchOfMoved? (oid : ObjectId) : Option BatchId :=
    gSbaDone.events.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved before ..)) =>
        if before.id == some oid && e.cause? == some (.stateBased .lethalDamage) then e.batch else none
      | _ => none)
  !fsEvents.isEmpty &&
    !regEvents.isEmpty &&
    fsEvents.all (·.batch == fsEvents[0]!.batch) &&
    regEvents.all (·.batch == regEvents[0]!.batch) &&
    fsEvents[0]!.batch != regEvents[0]!.batch &&
    (match batchOfMoved? ldId, batchOfMoved? hId, batchOfMoved? bId with
     | some bLd, some bH, some bB => bLd == bH && bLd != bB
     | _, _, _ => false)

/- Phase 4: batch multiplicity for "one or more" triggers vs. per-object
triggers (CR 603.2c). Simultaneous events in a single batch fire "one or more"
triggers once, while sequential batches fire them once per batch. -/
#guard
  let deathWatcher : CardDef :=
    { name := "Death Watcher"
      types := #[.enchantment]
      triggeredAbilities := #[
        TriggeredAbility.ofPattern .otherCreaturesDie (Instruction.drawFixed 1) (grouping := .oncePerBatch),
        TriggeredAbility.ofPattern .nontokenCreatureYouControlDies (Instruction.gainLifeFixed 1),
        TriggeredAbility.ofPattern .creatureCardPutIntoYourGy (Instruction.drawFixed 1) (grouping := .oncePerBatch),
        TriggeredAbility.ofPattern (.createTokens .you (.hasType .creature)) (Instruction.drawFixed 1) (grouping := .oncePerBatch),
        TriggeredAbility.ofPattern .creaturesYouControlBecomeTapped (Instruction.drawFixed 1) (grouping := .oncePerBatch)] }
  let gBase :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw deathWatcher me me) bear me me) hero me me
    let g := addPermanent g bear me me
    let g := (g.move g.battlefield.back!.id (.library me) none (libraryPosition := some .top)).1
    let g := addPermanent g hero me me
    let g := (g.move g.battlefield.back!.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let b := (gBase.battlefield.filter (·.name == bear.name))[0]!
  let h := (gBase.battlefield.filter (·.name == hero.name))[0]!
  -- 1. Simultaneous vs. sequential creature deaths
  let gSimulDie := gBase.withBatch none (fun g =>
    (g.destroyPermanent (g.object! b.id)).destroyPermanent (g.object! h.id))
  let simulOneOrMore := gSimulDie.waitingTriggers.filter (·.pattern == .otherCreaturesDie)
  let simulEach := gSimulDie.waitingTriggers.filter (·.pattern == .nontokenCreatureYouControlDies)
  let gSeqDie := (gBase.destroyPermanent (gBase.object! b.id)).destroyPermanent (gBase.object! h.id)
  let seqOneOrMore := gSeqDie.waitingTriggers.filter (·.pattern == .otherCreaturesDie)
  -- 2. Simultaneous vs. sequential mill of creature cards into your graveyard
  let gSimulMill := gBase.mill me 2
  let simulMillTrig := gSimulMill.waitingTriggers.filter (·.pattern == .creatureCardPutIntoYourGy)
  let gSeqMill := (gBase.mill me 1).mill me 1
  let seqMillTrig := gSeqMill.waitingTriggers.filter (·.pattern == .creatureCardPutIntoYourGy)
  -- 3. Simultaneous vs. sequential creature token creation
  let gSimulTok := gBase.createKindTokens me .humanSoldier 2
  let simulTokTrig := gSimulTok.waitingTriggers.filter (·.pattern == .createTokens .you (.hasType .creature))
  let gSeqTok := (gBase.createKindTokens me .humanSoldier 1).createKindTokens me .humanSoldier 1
  let seqTokTrig := gSeqTok.waitingTriggers.filter (·.pattern == .createTokens .you (.hasType .creature))
  -- 4. Simultaneous vs. sequential tapping of creatures you control
  let gSimulTap := gBase.withBatch none (fun g =>
    (g.becomeTapped (g.object! b.id)).becomeTapped (g.object! h.id))
  let simulTapTrig := gSimulTap.waitingTriggers.filter (·.pattern == .creaturesYouControlBecomeTapped)
  let gSeqTap := (gBase.becomeTapped (gBase.object! b.id)).becomeTapped (gBase.object! h.id)
  let seqTapTrig := gSeqTap.waitingTriggers.filter (·.pattern == .creaturesYouControlBecomeTapped)
  simulOneOrMore.size == 1 &&
    simulEach.size == 2 &&
    seqOneOrMore.size == 2 &&
    simulMillTrig.size == 1 &&
    seqMillTrig.size == 2 &&
    simulTokTrig.size == 1 &&
    seqTokTrig.size == 2 &&
    simulTapTrig.size == 1 &&
    seqTapTrig.size == 2

/- Phase 4:
1. `discardEntireHand` commits one batch per player hand discard (queueing
   `.discard .any` with `.perPlayerInBatch` once for a multi-card hand), and a batch in which two
   players discard queues it once per discarding player.
2. Unified `+1/+1` counter put evaluation fires both `onceEachTurn` abilities
   (`plusOneCreateInsectOnce`, `plusOneOnThisOnce`) and Invisible Woman on
   printed enters-with +1/+1 counters and `.explore` (which also applies
   `countersYouPut` / Doc Samson), while recording triggered events so a second
   +1/+1 counter event in the same turn does not re-trigger them.
3. `eventSuppressedByKarn` suppresses enters triggers (`tokenYouControlEnters`)
   without suppressing counter-put triggers (`youPutCountersOnGoblinOrcArmy`,
   `youPutLoyaltyCounters`, `youPutPlusOneOnOtherHeroYouControl`) on entering permanents
   (CR 122.6). -/
namespace Part0G49

private def isYouPutPlusOne (wt : WaitingTrigger) : Bool :=
  match wt.pattern with
  | .putCounters (some .you) (some .plusOnePlusOne) _ => true
  | _ => false

private def entersHero : CardDef :=
  { (creature "Enters Hero" ManaCost.empty #[.hero, .goblin] 1 1) with
    staticAbilities := #[.entersWithPlusOneCounters 2] }

#guard
  -- 1. discardEntireHand batching and per-player discard
  let discardWatcher : CardDef :=
    { name := "Discard Watcher"
      types := #[.enchantment]
      triggeredAbilities := #[TriggeredAbility.ofPattern (.discard .any) (Instruction.drawFixed 1)
        (grouping := .perPlayerInBatch)] }
  let gDisc0 := quiet (addPermanent miniAfterDraw discardWatcher me me)
  let discHandEff : Effect := { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard }
  let gDisc1 := gDisc0.applyEffect me discHandEff #[]
  let discEvents1 := gDisc1.events.filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let discTrig1 := gDisc1.waitingTriggers.filter (·.pattern == .discard .any)
  let gDiscBoth := gDisc0.withBatch none (fun g =>
    (g.applyEffect me discHandEff #[]).applyEffect opp discHandEff #[])
  let discTrigBoth := gDiscBoth.waitingTriggers.filter (·.pattern == .discard .any)
  -- 2. Unified +1/+1 counter put on printed entersWithPlusOneCounters and .explore + Doc Samson
  let insectWatcher : CardDef :=
    { (creature "Insect Watcher" ManaCost.empty #[.hero] 1 1) with
      triggeredAbilities := #[TriggeredAbility.resourcePlusOneCreateInsectOnce] }
  let selfOnceWatcher : CardDef :=
    { (creature "Self Once Watcher" ManaCost.empty #[.hero] 2 2) with
      triggeredAbilities := #[TriggeredAbility.resourcePlusOneOnThisOnce] }
  let wallWatcher : CardDef :=
    { (creature "Wall Watcher" ManaCost.empty #[.hero] 1 4) with
      triggeredAbilities := #[TriggeredAbility.resourcePlusOneOnHeroesCreateWall] }
  let docSamsonDef : CardDef :=
    { (creature "Doc Samson Test" ManaCost.empty #[.hero] 3 3) with
      staticAbilities := #[.extraCounterOnPermanents] }
  let gPlus0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw insectWatcher me me) selfOnceWatcher me me) wallWatcher me me
    let g := addPermanent g { name := "Noncreature Artifact", types := #[.artifact] } me me
    let g := addPermanent g entersHero me me
    let ehId := g.battlefield.back!.id
    let g := (g.move ehId (.hand me) none).1
    quiet g
  let noncreatureArt := (gPlus0.battlefield.filter (·.name == "Noncreature Artifact"))[0]!
  let gPlusArt := gPlus0.addPlusOnePlusOneTo noncreatureArt 1
  let ehHandId := (gPlusArt.player me).hand.back!
  let (gPlusEntered, ehBfId) := gPlusArt.putOntoBattlefield ehHandId me
  let plusTrigs1 := gPlusEntered.waitingTriggers.filter isYouPutPlusOne
  let gPlusSecond := gPlusEntered.addPlusOnePlusOneTo (gPlusEntered.object! ehBfId) 1
  let plusTrigs2 := gPlusSecond.waitingTriggers.filter isYouPutPlusOne
  -- Explore with Doc Samson and nonland top card
  let gExp0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw insectWatcher me me) docSamsonDef me me) bear me me
    let g := addPermanent g bear me me
    let topId := g.battlefield.back!.id
    let g := (g.move topId (.library me) none (libraryPosition := some .top)).1
    quiet g
  let explorer := (gExp0.battlefield.filter (·.name == bear.name))[0]!
  let gExp1 := gExp0.applyAbilityEffect me { body := .player (.explore .this) } #[] (some explorer.id)
  let explorerAfter := gExp1.object! explorer.id
  let expTrigs := gExp1.waitingTriggers.filter isYouPutPlusOne
  discEvents1.size >= 2 &&
  discEvents1.all (·.batch == discEvents1[0]!.batch) &&
  discTrig1.size == 1 &&
  discTrigBoth.size == 2 &&
  gPlusArt.waitingTriggers.isEmpty &&
  plusTrigs1.size == 3 &&
  plusTrigs2.size == 4 &&
  explorerAfter.status.plusOnePlusOne == 2 &&
  expTrigs.size == 1

#guard
  -- 3. Karn suppresses tokenYouControlEnters but not counter-put triggers on entering permanents,
  --    and youPutCountersOnGoblinOrcArmy only triggers on a Goblin/Orc/Army you control
  let karnDef : CardDef :=
    { name := "Karn Test"
      types := #[.planeswalker]
      loyalty := some 5
      staticAbilities := #[.enteringArtifactsCreaturesDontTrigger] }
  let counterAndTokenWatcher : CardDef :=
    { name := "Counter And Token Watcher"
      types := #[.enchantment]
      triggeredAbilities := #[
        TriggeredAbility.watchTokensEnterMayDraw,
        TriggeredAbility.ofPattern .youPutCountersOnGoblinOrcArmy (Instruction.drawFixed 1) (grouping := .oncePerBatch),
        TriggeredAbility.ofPattern .youPutLoyaltyCounters (Instruction.drawFixed 1),
        TriggeredAbility.resourcePlusOneOnHeroesCreateWall] }
  let artifactWalker : CardDef :=
    { name := "Artifact Walker"
      types := #[.artifact, .planeswalker]
      loyalty := some 3 }
  let oppGoblinDef : CardDef :=
    creature "Opp Goblin" ManaCost.empty #[.goblin] 1 1
  let gKarn0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw karnDef me me) counterAndTokenWatcher me me) oppGoblinDef opp opp
    let g := addPermanent g entersHero me me
    let ehId := g.battlefield.back!.id
    let g := (g.move ehId (.hand me) none).1
    let g := addPermanent g artifactWalker me me
    let awId := g.battlefield.back!.id
    let g := (g.move awId (.hand me) none).1
    quiet g
  let oppGoblin := (gKarn0.battlefield.filter (·.name == "Opp Goblin"))[0]!
  let gKarnOppGob := gKarn0.addPlusOnePlusOneTo oppGoblin 1 (byPlayer := some me)
  let karnHand := (gKarnOppGob.player me).hand
  let awHandId := karnHand.back!
  let ehKarnHandId := karnHand[karnHand.size - 2]!
  let (gKarn1, _) := gKarnOppGob.putOntoBattlefield ehKarnHandId me
  let (gKarn2, _) := gKarn1.putOntoBattlefield awHandId me
  let (gKarn3, _) := gKarn2.createToken me bear
  (gKarnOppGob.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).isEmpty &&
  (gKarn3.waitingTriggers.filter (·.pattern == .tokenYouControlEnters)).isEmpty &&
  (gKarn3.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1 &&
  (gKarn3.waitingTriggers.filter (·.pattern == .youPutLoyaltyCounters)).size == 1 &&
  (gKarn3.waitingTriggers.filter isYouPutPlusOne).size == 1

end Part0G49

end Mtg.Engine.EventTests
