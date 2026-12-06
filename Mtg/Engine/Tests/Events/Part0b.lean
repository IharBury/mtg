import Mtg.Engine.Catalog.Hobbit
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
namespace Part0G42

private def landDef : CardDef := { name := "Event Forest", types := #[.land], subtypes := #[.forest] }

private def g0 : Game :=
  let g := addPermanent (addPermanent miniAfterDraw landDef me me) landDef me me
  addPermanent (addPermanent g bear me me) hero me me

private def l1 : GameObject := (g0.battlefield.filter (·.name == "Event Forest"))[0]!
private def l2 : GameObject := (g0.battlefield.filter (·.name == "Event Forest"))[1]!
private def b : GameObject := (g0.battlefield.filter (·.name == bear.name))[0]!
private def h : GameObject := (g0.battlefield.filter (·.name == hero.name))[0]!

-- 1 & 2. Exiling multiple lands or multiple permanents until next end step shares one cause
#guard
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
  landExileCauses.size == 2 &&
    landExileCauses[0]! == landExileCauses[1]! &&
    nextEndTrigCauses.size == 2 &&
    nextEndTrigCauses[0]! == nextEndTrigCauses[1]! &&
    gNextEndTrig.delayedTriggers.size == 2 &&
    gNextEndTrig.delayedTriggers.all (fun dt => dt.cause == nextEndTrigCauses[0]!)

-- 3. Impulse exile until next turn / this turn shares cause between move and play-permission effect
#guard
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
  playNextMoveCauses.size == 1 &&
    playNextEffCauses.size == 1 &&
    playNextMoveCauses[0]! == playNextEffCauses[0]! &&
    playThisMoveCauses.size == 1 &&
    playThisEffCauses.size == 1 &&
    playThisMoveCauses[0]! == playThisEffCauses[0]!

-- 4 & 5. Reveal-until-creature and `resolveCascade` + `.decline` each share one cause
#guard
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
  revMoveCauses.size == 3 &&
    revMoveCauses.all (· == revMoveCauses[0]!) &&
    cascMoveCauses.size == 6 &&
    cascMoveCauses.all (· == cascMoveCauses[0]!)

end Part0G42


end Mtg.Engine.EventTests
