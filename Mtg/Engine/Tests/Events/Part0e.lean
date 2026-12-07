import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 1 isolation: applying `PermanentEvent.attached`, `PermanentEvent.unattached`,
Layer 2 `ContinuousEffectSpec.control`, and `PermanentEvent.designation (.goaded byPlayer)`
updates `attachedTo`, `controllerOf`, `controlChanged`, `goaded`, and `goadedBy`
in isolation (CR 701.3 / 110.2 / 613.1b / 701.15b). -/
#guard
  let g0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let bEv := g0.snapshot b
  let hEv := g0.snapshot h
  let g1 := g0.applyChange (.rules (.permanent (.attached hEv b.id none)))
  let g2 := g1.applyChange (.rules (.permanent (.unattached hEv b.id)))
  let g3 := g2.changeControl b opp
  let g4 := g3.changeControl (g3.object! b.id) me
  let g5 := g4.applyChange (.rules (.permanent (.designation bEv (.goaded me) true)))
  let g6 := g5.applyChange (.rules (.permanent (.designation bEv (.goaded opp) true)))
  let g7 := g6.expireGoadedFor me
  let g8 := g7.expireGoadedFor opp
  let heroToPlayer := GameEvent.damagedPlayer 1 hEv opp 2 true (cause := testCause)
  let bearToHero := GameEvent.damaged 1 bEv hEv 2 false (cause := testCause)
  (g1.object! h.id) == { h with attachedTo := some b.id, timestamp := g0.timestamp + 1 } &&
    (g2.object! h.id) == { h with attachedTo := none, timestamp := g0.timestamp + 1 } &&
    (g3.object! b.id) == { b with status := { b.status with summoningSick := true, controlChanged := true } } &&
    g3.controllerOf (g3.object! b.id) == some opp &&
    g3.controlChanged (g3.object! b.id) &&
    g4.controllerOf (g4.object! b.id) == some me &&
    (g5.object! b.id).status.goaded &&
    (g5.object! b.id).status.goadedBy == #[me] &&
    (g6.object! b.id).status.goaded &&
    (g6.object! b.id).status.goadedBy == #[me, opp] &&
    (g7.object! b.id).status.goaded &&
    (g7.object! b.id).status.goadedBy == #[opp] &&
    !(g8.object! b.id).status.goaded &&
    (g8.object! b.id).status.goadedBy.isEmpty &&
    (let gPerm := (g8.applyChange (.rules (.permanent (.designation bEv (.goaded me false) true)))).expireGoadedFor me
     (gPerm.object! b.id).status.goaded &&
       (gPerm.object! b.id).status.goadedBy == #[me] &&
       (gPerm.object! b.id).status.goadedUntilNextTurnOf.isEmpty) &&
    (let dtCreature : CardDef := { bear with name := "Deathtouch Bear", keywords := #[Keyword.deathtouch] }
     let gDt := quiet (addPermanent miniAfterDraw dtCreature me me)
     let c := (gDt.battlefield.filter (·.name == "Deathtouch Bear"))[0]!
     let gNoDt := gDt.markDamageOn c 1 "1 damage"
     let gWithDt := gDt.markDamageOn c 1 "1 deathtouch damage" (deathtouch := true)
     (gNoDt.events.any fun e =>
       match e.change with
       | .rules (.damage (.dealt pkts)) => pkts.any (·.source.id.isNone)
       | _ => false) &&
       !gNoDt.deathtouchDealtSinceLastSba c.id &&
       gWithDt.deathtouchDealtSinceLastSba c.id) &&
    eventMatchesViaCore g0 heroToPlayer me (some h.id) .heroesYouControlDealDamageToPlayer &&
    !eventMatchesViaCore g0 bearToHero me (some h.id) .heroesYouControlDealDamageToPlayer &&
    !eventMatchesViaCore g0 (GameEvent.moved 1 (g0.snapshot b)
      .stack .battlefield (cause := testCause)) me (some b.id) .anotherCreatureYouControlEnters &&
    eventMatchesViaCore g0 (GameEvent.moved 1 (g0.snapshot h)
      .stack .battlefield (cause := testCause)) me (some b.id) .anotherCreatureYouControlEnters

/- Phase 2 isolation: applying `ZoneEvent.moved`, `ZoneEvent.created`, and
`ZoneEvent.ceasedToExist` via `Game.applyChange` atomically updates `g.objects`,
zone lists (`hand`, `graveyard`, `library`), `nextObjectId`, and `timestamp`
(CR 400.7 / 111.1 / 704.5d). -/
#guard
  let g0 := quiet miniAfterDraw
  let hand0 := (g0.player me).hand
  let cardId := hand0[0]!
  let card := g0.object! cardId
  let nextId0 := g0.nextObjectId
  let ts0 := g0.timestamp
  let newId : ObjectId := ⟨nextId0⟩
  let afterObj : EventObject :=
    { (g0.snapshot card) with
      id := some newId
      zone := .battlefield
      controller := some me
      tapped := true
      counters := #[(.plusOnePlusOne, 2)] }
  let g1 := g0.applyChange (.rules (.zone (.moved
    (g0.snapshot card) afterObj (.hand me) .battlefield
    .put (some me) #[(.plusOnePlusOne, 2)] none)))
  let tokId : ObjectId := ⟨g1.nextObjectId⟩
  let tokSnap : EventObject :=
    { id := some tokId
      name := "Treasure"
      owner := me
      controller := some me
      zone := .battlefield
      token := true
      types := #[.artifact]
      subtypes := #[.treasure]
      tapped := true }
  let g2 := g1.applyChange (.rules (.zone (.created tokSnap me)))
  let g3 := g2.applyChange (.rules (.zone (.ceasedToExist tokSnap)))
  !(g1.player me).hand.contains cardId &&
    (g1.findObject? cardId).isNone &&
    (g1.object! newId).zone == .battlefield &&
    (g1.object! newId).status.tapped &&
    (g1.object! newId).status.plusOnePlusOne == 2 &&
    g1.nextObjectId == nextId0 + 1 &&
    g1.timestamp == ts0 + 1 &&
    (g2.object! tokId).zone == .battlefield &&
    (g2.object! tokId).status.tapped &&
    g2.nextObjectId == nextId0 + 2 &&
    (g3.findObject? tokId).isNone

/- Phase 2 isolation: enters-with counters (planeswalker loyalty, printed +1/+1,
shield, indestructible, Saga first lore counter, and impending time counters)
and enters-tapped status are part of `ZoneEvent.moved.after` and `entersWith`
with zero post-entry counter or tap events, and `GameEvent.countersPut` includes
both `PermanentEvent.counters` and `ZoneEvent.moved.entersWith` (CR 122.6 /
306.5b / 614.1c / 614.12 / 715.3a). -/
namespace Part0G33

private def testPlaneswalker : CardDef :=
  { name := "Test Planeswalker"
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 4 }

#guard
  let tapPlusCreature : CardDef :=
    { bear with
      name := "Tapped Plus Bear"
      staticAbilities := #[
        .entersTapped,
        .entersWithPlusOneCounters 2,
        .entersWithShield 1,
        .entersWithIndestructibleCounter
      ] }
  let testSaga : CardDef :=
    { name := "Test Saga"
      types := #[.enchantment]
      subtypes := #[.saga]
      triggeredAbilities := #[
        TriggeredAbility.sagaChapter 1 (Effect.gainLife 1),
        TriggeredAbility.sagaChapter 2 (Effect.gainLife 2)] }
  let testImpending : CardDef :=
    { bear with
      name := "Impending Bear"
      keywords := #[.impending 3 (CostSpec.ofGeneric 1)] }
  let g0 := insertObject (quiet miniAfterDraw) tapPlusCreature me (.hand me)
  let g0 := insertObject g0 testPlaneswalker me (.hand me)
  let g0 := insertObject g0 testSaga me (.hand me)
  let g0 := insertObject g0 testImpending me .stack (some me) { counters := #[(.time, 3)] }
  let cid := ((g0.player me).hand.filter (fun id => (g0.object! id).name == "Tapped Plus Bear"))[0]!
  let pwid := ((g0.player me).hand.filter (fun id => (g0.object! id).name == "Test Planeswalker"))[0]!
  let sagaId := ((g0.player me).hand.filter (fun id => (g0.object! id).name == "Test Saga"))[0]!
  let impId := (g0.objects.filter (fun o => o.name == "Impending Bear" && o.zone == .stack))[0]!.id
  let (g1, permId) := (quiet g0).putOntoBattlefield cid me
  let g1 := g1.afterPermanentEnters (g1.object! permId)
  let (g1, pwPermId) := g1.putOntoBattlefield pwid me
  let g1 := g1.afterPermanentEnters (g1.object! pwPermId)
  let (g1, sagaPermId) := g1.putOntoBattlefield sagaId me
  let g1 := g1.afterPermanentEnters (g1.object! sagaPermId)
  let (g1, impPermId) := g1.putOntoBattlefield impId me
  let g1 := g1.afterPermanentEnters (g1.object! impPermId)
  let moveEvents := g1.events.filterMap (fun e =>
    match e.change with
    | .rules (.zone (.moved before after fromZone toZone _ _ entersWith _)) =>
      some (before, after, fromZone, toZone, entersWith)
    | _ => none)
  let separateCounterEvents := g1.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.counters _ _ _ _)) => true
    | _ => false)
  let separateTapEvents := g1.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.tapped _ _)) => true
    | _ => false)
  let putProjection := GameEvent.countersPut g1.events
  moveEvents.size == 4 &&
  putProjection.any (fun (o, k, n, _) => o.id == some impPermId && k == .time && n == 3) &&
  putProjection.any (fun (o, k, n, _) => o.id == some sagaPermId && k == .lore && n == 1) &&
  putProjection.any (fun (o, k, n, _) => o.id == some pwPermId && k == .loyalty && n == 4) &&
  putProjection.any (fun (o, k, n, _) => o.id == some permId && k == .indestructible && n == 1) &&
  putProjection.any (fun (o, k, n, _) => o.id == some permId && k == .shield && n == 1) &&
  putProjection.any (fun (o, k, n, _) => o.id == some permId && k == .plusOnePlusOne && n == 2) &&
  (let (_, after, _, _, entersWith) := moveEvents[3]!
   after.counters.count .time == 3 &&
     entersWith.count .time == 3) &&
  (let (_, after, _, _, entersWith) := moveEvents[2]!
   after.counters.count .lore == 1 &&
     entersWith.count .lore == 1) &&
  (let (_, after, _, _, entersWith) := moveEvents[1]!
   after.counters.count .loyalty == 4 &&
     entersWith.count .loyalty == 4) &&
  (let (_, after, _, toZone, entersWith) := moveEvents[0]!
   toZone == .battlefield &&
     after.tapped &&
     after.counters.count .plusOnePlusOne == 2 &&
     after.counters.count .shield == 1 &&
     after.counters.count .indestructible == 1 &&
     entersWith.count .plusOnePlusOne == 2 &&
     entersWith.count .shield == 1 &&
     entersWith.count .indestructible == 1) &&
  separateTapEvents.isEmpty &&
  separateCounterEvents.isEmpty

#guard
  let (gTok, pwTok) := (quiet miniAfterDraw).createToken me testPlaneswalker
  let gTok := gTok.afterPermanentEnters (gTok.object! pwTok.id)
  (gTok.object! pwTok.id).status.loyaltyCounters == 4

end Part0G33


/- Phase 2 isolation: `followMoved`, `lastKnownBefore?`, and `lastKnownCounters`
are pure queries over `ZoneEvent.moved` in `g.events`, and `Game.snapshot`
populates characteristics and status on `before` when a permanent leaves the
battlefield (CR 400.7 / 113.7a / 608.2h). Also verifies that a sacrifice
redirected to exile by a replacement effect (CR 614.6 / 701.21a) preserves
`verb == .sacrifice` on the `.exile` move. -/
#guard
  let g0 := quiet (addPermanent miniAfterDraw bear me me)
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let g1 := (g0.addPlusOnePlusOneTo b 2).pumpPermanent (g0.object! b.id) 1 1
  let (g2, gyId) := g1.move b.id (.graveyard me) (verb := some .sacrifice) (actor := some me)
  let (g3, exId) := g2.move gyId .exile none
  let (g4, tok) := (quiet g0).createToken me treasureToken
  let g4 := g4.createEffect (.exileIfDiesUntilEot tok.id)
  let g5 := (quiet g4).sacrificeToGraveyard (g4.object! tok.id) "sacrificed"
  g3.followMoved b.id == exId &&
    g3.lastKnownCounters b.id == #[(.plusOnePlusOne, 2)] &&
    (match g3.lastKnownBefore? b.id with
     | some before =>
       before.name == "Event Bear" &&
         before.zone == .battlefield &&
         before.power == some 5 &&
         before.toughness == some 5 &&
         before.counters.count .plusOnePlusOne == 2
     | none => false) &&
    g2.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice (some actor) _ _)) =>
        actor == me
      | _ => false) &&
    g5.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved before _ .battlefield .exile .sacrifice _ _ _)) =>
        before.id == some tok.id
      | _ => false) &&
    !g5.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield (.graveyard _) _ _ _ _)) => true
      | _ => false)

/- Phase 2 isolation: `ZoneEvent.moved` and `ZoneEvent.created` are the sole
writers of the objects they install (preserving full `printed` `CardDef`,
`summoningSick`, `attackingWhom`, `returnedAsArtifact`, `onlyFoodArtifact`,
`wasCast`, and stack-copy metadata), with zero `EngineChange.setObject`
events. -/
#guard
  let g0 := insertObject (quiet (miniAfterDraw.beginStep .declareAttackers)) bear me (.hand me)
  let cid := ((g0.player me).hand.filter (fun id => (g0.object! id).name == "Event Bear"))[0]!
  let (g1, permId) := (quiet g0).putOntoBattlefield cid me
    (tapped := true) (summoningSick := false)
    (attacking := true) (attackingTarget := some (.player opp))
    (returnedAsArtifact := true) (onlyFoodArtifact := true)
  let (_, tok) := (quiet g1).createToken me treasureToken
    (tapped := true) (attacking := true) (attackingTarget := some (.player opp))
  let (_, atkTok) := (quiet g1).createToken me { bear with name := "Token Bear", isToken := true }
    (tapped := true) (attacking := true) (attackingTarget := some (.player opp))
  let perm := g1.object! permId
  perm.status.tapped &&
    !perm.status.summoningSick &&
    perm.status.attacking &&
    perm.status.attackingTarget == some (.player opp) &&
    g1.returnedAsArtifact perm &&
    g1.onlyFoodArtifact perm &&
    !g1.wasCast permId &&
    perm.printed == bear &&
    tok.printed.activatedAbilities.size == treasureToken.activatedAbilities.size &&
    !tok.status.attacking &&
    tok.status.attackingTarget == none &&
    atkTok.status.attacking &&
    atkTok.status.attackingTarget == some (.player opp)

/- Phase 3: `PlayerEvent` (`.scried`, `.surveilled`, `.beheld`, `.proliferated`,
`.sheHulkDealtDamage`, `.manaEmptied`, `.lost`, `.leftGame`), `StackObjectEvent`
(`.resolved`), and `PermanentEvent` (`.phasedOut`, `.phasedIn`, `.transformed`,
`.turnedFaceUp`, `.removedFromCombat`) record directly as `RulesEvent`s with
classified `EventCause`s; `applyPlayerEvent` and `applyPermanentEvent` update
game state in isolation; finished scry/surveil/proliferate populate their
chosen piles/targets; a resolving pump has cause `.oneShotEffect`; a cleanup
"this turn" expiry has cause `.turnBased .cleanupClear`; and an effect-behold
(`beholdAndMaybeUntap`) has cause `.oneShotEffect` rather than `.costPayment`
(CR 500.5 / 511.3 / 514.2 / 608 / 610 / 701.22 / 701.25 / 701.27 / 701.34 /
701.4 / 702.26 / 704.5a–c). -/
namespace Part0G36

private def dfcBear : CardDef :=
  { bear with
    name := "Front Bear"
    otherFace := some { hero with name := "Back Hero" } }

private def g0 := quiet (addPermanent miniAfterDraw dfcBear me me)

private def b := (g0.battlefield.filter (·.name == "Front Bear"))[0]!

private def gPump := (quiet g0).withResolvingContext (some b.id) me (fun g =>
  g.createEffect (.pump b.id 2 2))

private def gScry0 := (quiet miniAfterDraw).beginScry me 2

private def looked := gScry0.scryLookedIds me 2

private def topChoice := #[looked[0]!]

private def botChoice := #[looked[1]!]

private def gScryDone :=
  match gScry0.finishScry me topChoice botChoice with
  | .ok g => g
  | .error _ => gScry0

#guard
  let g1 := g0.beholdQuality me .bear (cause := some (.costPayment .behold me (some b.id)))
  let g2 := g1.phaseOut (g1.object! b.id) (cause := some (.turnBased .phaseInOut))
  let g3 := g2.phaseInControlled me
  let g4 := g3.record (GameEvent.transformed g3.turnNumber (g3.snapshot (g3.object! b.id)) true
    (cause := .oneShotEffect (some ⟨g3.nextEffectId⟩) (some b.id) (some me)))
  let g5 := g4.record (GameEvent.resolved g4.turnNumber me 1 (g4.snapshot (g4.object! b.id)))
  let libAfter := (gScryDone.player me).library
  (g1.beheldQualities me).contains .bear &&
  g1.beheldQualities me == #[.bear] &&
  (g2.object! b.id).status.phasedOut &&
  !(g3.object! b.id).status.phasedOut &&
  (g4.object! b.id).status.transformed &&
  (g4.object! b.id).name == "Back Hero" &&
  g5.loggedResolutions me == 1 &&
  gScryDone.loggedScried me &&
  libAfter.back? == some topChoice[0]! &&
  libAfter[0]? == some botChoice[0]! &&
  g1.events.any (fun e =>
      e.change == .rules (.player (.beheld me .bear)) &&
        e.cause? == some (.costPayment .behold me (some b.id))) &&
  g2.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.phasedOut o false)) => o.id == some b.id && e.cause? == some (.turnBased .phaseInOut)
      | _ => false) &&
  g3.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.phasedIn o false)) => o.id == some b.id && e.cause? == some (.turnBased .phaseInOut)
      | _ => false) &&
  gPump.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.continuousEffect (.created _ (.layered (.objects #[id]) (.ptModify 2 2) .untilEndOfTurn))),
        some (.oneShotEffect _ (some sid) (some ctrl)) =>
        id == b.id && sid == b.id && ctrl == me
      | _, _ => false)

#guard
  let gCleanup := ((quiet gPump).clearEOT).clearTurnActivations
  let gBeholdEff :=
    ((quiet g0).becomeTapped (g0.object! b.id)
      (cause := some (.oneShotEffect (some ⟨g0.nextEffectId⟩) (some b.id) (some me)))).withResolvingContext
      (some b.id) me (fun g => (g.beholdQuality me .bear).untapPermanent (g.object! b.id))
  let gMana := ((quiet miniAfterDraw).addMana me (.colored .red) 2).emptyManaPools
  let gCombat := ((quiet g0).markAttacking b.id).clearCombat
  gCleanup.events.any (fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) =>
        e.cause? == some (.turnBased .cleanupClear)
      | _ => false) &&
  gBeholdEff.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.player (.beheld p sub)), some (.oneShotEffect _ _ (some ctrl)) =>
        p == me && sub == .bear && ctrl == me
      | _, _ => false) &&
  gScryDone.events.any (fun e =>
      match e.change with
      | .rules (.player (.scried p top bottom 2 2)) =>
        p == me && top == topChoice && bottom == botChoice
      | _ => false) &&
  gMana.events.any (fun e =>
      e.change == .rules (.player (.manaEmptied me #[{ mana := .colored .red }, { mana := .colored .red }] false)) &&
        e.cause? == some (.turnBased .emptyManaPools)) &&
  (gMana.player me).manaPool.isEmpty &&
  gCombat.events.any (fun e =>
      match e.change with
      | .rules (.combat (.removedFromCombat o)) =>
        o.id == some b.id && e.cause? == some (.turnBased .removeFromCombatAtEndOfCombat)
      | _ => false) &&
  !(gCombat.object! b.id).status.attacking

end Part0G36


/- Phase 3: scry preserves printed `asked` count and resolving spell/ability
controller; proliferate records `PermanentEvent.counters` for non-+1/+1
counters under the proliferate `.oneShotEffect` cause; delayed end-step
triggers retain the source and `EffectId` allocated when the delay was set up;
and `storeCombatAssignments` records `DamageEvent.combatAssigned` under
`.turnBased (.assignCombatDamage _)`. -/
#guard
  let g0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
  let b := (g0.battlefield.filter (·.name == bear.name))[0]!
  let h := (g0.battlefield.filter (·.name == hero.name))[0]!
  let lib := (g0.player me).library
  let oneCard := lib.extract (lib.size - 1) lib.size
  let gScryOne :=
    (retainLibrary g0 me oneCard).withResolvingContext (some h.id) opp (fun g =>
      g.beginScry me 3)
  let gScryOneDone :=
    match gScryOne.finishScry me oneCard #[] with
    | .ok g => g
    | .error _ => gScryOne
  let gProlif0 :=
    ((quiet g0).recordPutCounters b.id .stun 1).withResolvingContext (some h.id) me (fun g =>
      g.change (.pending (.chooseProliferate me 1)))
  let gProlifDone :=
    match gProlif0.finishProliferate me #[.permanent b.id] with
    | .ok g => g
    | .error _ => gProlif0
  let gBlink :=
    (quiet g0).withResolvingContext (some h.id) me (fun g =>
      g.exileUntilNextEndStep (g.object! b.id))
  let exileCause? : Option EventCause :=
    gBlink.events.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .battlefield .exile ..)) => e.cause?
      | _ => none)
  let gReturned := ((quiet gBlink).beginStep .end).resolveTop
  let returnCause? : Option EventCause :=
    gReturned.events.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .exile .battlefield ..)) => e.cause?
      | _ => none)
  let gAssign :=
    match ((quiet g0).markAttacking b.id).storeCombatAssignments true #[] with
    | .ok g => g
    | .error _ => g0
  gScryOneDone.events.any (fun e =>
    match e.change, e.cause? with
    | .rules (.player (.scried p top bottom 1 3)), some (.oneShotEffect _ (some sid) (some ctrl)) =>
      p == me && top == oneCard && bottom.isEmpty && sid == h.id && ctrl == opp
    | _, _ => false) &&
  gProlifDone.events.any (fun e =>
    match e.change, e.cause? with
    | .rules (.permanent (.counters (.object o) .stun (.put 1) (some actor))),
      some (.oneShotEffect _ _ (some ctrl)) =>
      o.id == some b.id && actor == me && ctrl == me
    | _, _ => false) &&
  (match exileCause?, returnCause? with
   | some (.oneShotEffect (some id1) (some sid1) (some ctrl1)),
     some (.oneShotEffect (some id2) (some sid2) (some ctrl2)) =>
     id1 == id2 && sid1 == h.id && sid2 == h.id && ctrl1 == me && ctrl2 == me
   | _, _ => false) &&
  gAssign.events.any (fun e =>
    match e.change with
    | .rules (.combat (.damageAssigned false true _)) =>
      e.cause? == some (.turnBased (.assignCombatDamage false))
    | _ => false)

/- Phase 3: linked-exile returns preserve the exiling one-shot `EventCause`
(CR 610.3); Loki's pending-copy `effectUpdated` uses the move's `happenedCause`;
permanent, Aura, and Adventure spells finish resolving with `.gameRule` causes
(CR 608.3 / 303.4h / 716.3d); and declined crew / boast activations cease with
`.gameRule .reversedActivation` without logging `GameEvent.activated`, while
accepted boast exiles use `.costPayment .exile` (CR 602.2b / 734.1). -/
#guard
  let g0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
  let b := (g0.battlefield.filter (·.name == bear.name))[0]!
  let h := (g0.battlefield.filter (·.name == hero.name))[0]!
  let (gLink0, sharedCause) := g0.allocDelayedCause (some me) (some h.id)
  let gLink1 := gLink0.exileUntilSourceLeaves (some h.id) b (cause := some sharedCause)
  let effIdAfterExile := gLink1.nextEffectId
  let gLinkReturn :=
    gLink1.withResolvingContext (some b.id) opp (fun g =>
      (g.move h.id (.graveyard me) none).1)
  let linkReturnCause? : Option EventCause :=
    gLinkReturn.events.findSomeRev? (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .exile .battlefield ..)) => e.cause?
      | _ => none)
  let lokiInitCause := EventCause.oneShotEffect (some ⟨g0.nextEffectId⟩) (some h.id) (some me)
  let gLoki0 := g0.registerDelayedTrigger
    { controller := me, source := some h, kind := .copyNextInstantSorceryThisTurn (some (some h.id, 0)), cause := lokiInitCause }
  let destroyCause := EventCause.oneShotEffect (some ⟨gLoki0.nextEffectId⟩) (some b.id) (some opp)
  let (gLokiLeft, _) := (quiet gLoki0).move h.id (.graveyard me) none (cause := some destroyCause)
  let gPermStack :=
    let (g, sid) := (quiet g0).move b.id .stack (some me) (verb := some .cast) (actor := some me)
      (cause := some (.gameRule .spellCast))
    (quiet (g.putStackEntry me sid)).resolveTop
  let vehicleDef : CardDef :=
    { name := "Test Vehicle"
      types := #[.artifact]
      subtypes := #[.vehicle]
      power := some (.fixed 4)
      toughness := some (.fixed 4)
      keywords := #[.crew 2]
      activatedAbilities := #[ActivatedAbility.crewAbility 2] }
  let gCrew0 := quiet (addPermanent g0 vehicleDef me me)
  let v := (gCrew0.battlefield.filter (·.name == "Test Vehicle"))[0]!
  let gCrewStarted :=
    match gCrew0.activateAbility me v.id 0 with
    | .ok g => g
    | .error _ => gCrew0
  let gCrewUnpayable :=
    (gCrewStarted.becomeTapped (gCrewStarted.object! b.id)).becomeTapped (gCrewStarted.object! h.id)
  let gCrewDeclined :=
    match gCrewUnpayable.answerResolutionChoice me .decline with
    | .ok g => g
    | .error _ => gCrewUnpayable
  let blackCard : CardDef :=
    { name := "Dark Ritual15"
      manaCost := { symbols := Array.replicate 15 (.colored .black) }
      types := #[.instant] }
  let zemoDef : CardDef :=
    { name := "Baron Helmut Zemo"
      types := #[.creature]
      subtypes := #[.human, .villain]
      power := some (.fixed 3)
      toughness := some (.fixed 3)
      activatedAbilities := #[ActivatedAbility.zemoBoastAbility] }
  let (gZemo0, gyCardId) :=
    let g := addPermanent g0 blackCard me me
    let c := (g.battlefield.filter (·.name == "Dark Ritual15"))[0]!
    g.move c.id (.graveyard me) none
  let gZemo1 :=
    (addPermanent gZemo0 zemoDef me me).record (GameEvent.stepBegan gZemo0.turnNumber .declareAttackers me)
  let z := (gZemo1.battlefield.filter (·.name == "Baron Helmut Zemo"))[0]!
  let gZemo2 :=
    (quiet gZemo1).record (GameEvent.attackersDeclared gZemo1.turnNumber me #[(gZemo1.snapshot z, .player opp)])
  let gZemoStarted :=
    match gZemo2.activateAbility me z.id 0 with
    | .ok g => g
    | .error _ => gZemo2
  let gZemoAccepted :=
    match gZemoStarted.answerResolutionChoice me (.objects #[gyCardId]) with
    | .ok g => g
    | .error _ => gZemoStarted
  linkReturnCause? == some sharedCause &&
    gLinkReturn.nextEffectId == effIdAfterExile + 1 &&
    (gLokiLeft.lastKnownBefore? h.id).bind (·.power) == some (g0.power h) &&
    gLokiLeft.delayedTriggers.size == 1 &&
    gPermStack.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .stack .battlefield ..)) =>
        e.cause? == some (EventCause.gameRule .permanentSpellResolved)
      | _ => false) &&
    !gCrewDeclined.events.any (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated ..)) => true
      | _ => false) &&
    !gCrewDeclined.events.any (fun e =>
      match e.change with
      | .rules (.zone (.ceasedToExist _)) => true
      | _ => false) &&
    gCrewDeclined.stack.isEmpty &&
    gZemoAccepted.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved _ _ (.graveyard _) .exile ..)), some (.costPayment .exile payer (some _)) =>
        payer == me
      | _, _ => false) &&
    gZemoAccepted.events.any (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated ..)) => e.cause? == some (EventCause.gameRule .abilityActivated)
      | _ => false)

/- Phase 3: `GameEvent.activated`, loyalty counter costs, and loyalty activation
triggers only fire when activation cost payment completes (`becomeActivated`,
CR 602.2b / 606.4), so reversing a proposed activation before cost payment
finishes (CR 734.1) leaves no `activated` event, loyalty counter cost event, or
waiting triggers; `.transformIncubator` records `PermanentEvent.transformed`
under a `.oneShotEffect` cause (CR 701.27g / 111.10i); and spell/ability
`phaseOut` records `PermanentEvent.phasedOut` under the resolving `.oneShotEffect`
cause without emitting spurious `ContinuousEffectEvent.expired` records for
printed static abilities (CR 702.26b / 702.26f). -/
#guard
  let pwWithMana : CardDef :=
    { name := "Test Planeswalker"
      types := #[.planeswalker]
      activatedAbilities :=
        #[{ cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .loyalty (.plus 1)]
            effect := {} }] }
  let myWatcher : CardDef :=
    { name := "Loyalty Watcher"
      types := #[.enchantment]
      triggeredAbilities :=
        #[TriggeredAbility.ofPattern (.youActivateLoyaltyAbility 0) (Instruction.drawFixed 1),
          TriggeredAbility.ofPattern .youPutLoyaltyCounters (Instruction.drawFixed 1)] }
  let oppWatcher : CardDef :=
    { name := "Opp Loyalty Watcher"
      types := #[.enchantment]
      triggeredAbilities :=
        #[TriggeredAbility.ofPattern .opponentActivatesLoyaltyAbility (Instruction.drawFixed 1)] }
  let gPw0 :=
    let g := addPermanent miniAfterDraw pwWithMana me me
    let pw := (g.battlefield.filter (·.name == "Test Planeswalker"))[0]!
    let g := g.recordPutCounters pw.id .loyalty 3
    let g := addPermanent (addPermanent g myWatcher me me) oppWatcher opp opp
    quiet g
  let pw := (gPw0.battlefield.filter (·.name == "Test Planeswalker"))[0]!
  let gPwProposed :=
    match gPw0.activateAbility me pw.id 0 with
    | .ok g => g
    | .error _ => gPw0
  let proposedAbId := gPwProposed.proposedSpell.get!.spellId
  let gPwReversed := gPwProposed.reverseProposedSpell
  let gPwPaid :=
    match (gPwProposed.addMana me .colorless 2).apply me .pay with
    | .ok g => g
    | .error _ => gPwProposed
  let gPwInGy :=
    ((gPwProposed.addMana me .colorless 2).move pw.id (.graveyard me) none).1
  let gPwInGyPaid :=
    match gPwInGy.apply me .pay with
    | .ok g => g
    | .error _ => gPwInGy
  !gPwProposed.loggedActivatedLoyalty me &&
  !gPwReversed.loggedActivatedLoyalty me &&
  gPwProposed.waitingTriggers.isEmpty &&
  gPwReversed.waitingTriggers.isEmpty &&
  gPwReversed.stack.isEmpty &&
  !gPwReversed.loyaltyActivatedThisTurn pw.id &&
  (gPwReversed.object! pw.id).status.loyaltyCounters == 3 &&
  !gPwReversed.log.any (fun s => mentions s "loyalty counter(s)") &&
  !gPwReversed.events.any (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated ..)) | .rules (.permanent (.counters ..)) => true
      | _ => false) &&
  proposedAbId != pw.id &&
  gPwPaid.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.counters (.object o) .loyalty (.put 1) (some actor))),
        some (.costPayment .loyalty payer (some forId)) =>
        o.id == some pw.id && actor == me && payer == me && forId == proposedAbId
      | _, _ => false) &&
  !gPwInGy.sourceStillPayable gPwInGy.proposedSpell.get! &&
  gPwInGyPaid.stack.isEmpty &&
  !gPwInGyPaid.loggedActivatedLoyalty me &&
  !gPwInGyPaid.events.any (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated ..)) | .rules (.permanent (.counters ..)) => true
      | _ => false)

#guard
  let baubleDef : CardDef :=
    { name := "Test Bauble"
      types := #[.artifact]
      activatedAbilities :=
        #[{ cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
            effect := {} }] }
  let gWb0 :=
    let g := addPermanent miniAfterDraw baubleDef me me
    let g := g.addMana me .colorless 2
    quiet g
  let wb := (gWb0.battlefield.filter (·.name == "Test Bauble"))[0]!
  let gWbPaid :=
    match gWb0.activateAbility me wb.id 0 with
    | .ok g =>
      match g.apply me .pay with
      | .ok g' => g'
      | .error _ => g
    | .error _ => gWb0
  let incDef : CardDef :=
    { name := "Incubator Token"
      types := #[.artifact]
      subtypes := #[.incubator]
      otherFace := some
        { name := "Phyrexian"
          types := #[.artifact, .creature]
          subtypes := #[.phyrexian]
          power := some (.fixed 0)
          toughness := some (.fixed 0)
          isToken := true } }
  let gInc0 := quiet (addPermanent miniAfterDraw incDef me me)
  let inc := (gInc0.battlefield.filter (·.name == "Incubator Token"))[0]!
  let gIncTransformed :=
    gInc0.withResolvingContext (some inc.id) me (fun g =>
      g.applyAbilityEffect me { body := .permanent (.transform .this) } #[] (some inc.id))
  let incAfter := gIncTransformed.object! inc.id
  let staticCreature : CardDef :=
    { name := "Static Bear"
      types := #[.creature]
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      activatedAbilities := #[ActivatedAbility.zemoBoastAbility] }
  let gPhase0 := quiet (addPermanent (addPermanent miniAfterDraw staticCreature me me) hero me me)
  let sb := (gPhase0.battlefield.filter (·.name == "Static Bear"))[0]!
  let h := (gPhase0.battlefield.filter (·.name == hero.name))[0]!
  let gPhasedOut :=
    gPhase0.withResolvingContext (some h.id) me (fun g => g.phaseOut sb)
  let expiredCause? : Option EventCause :=
    gPhasedOut.events.findSome? (fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) => e.cause?
      | _ => none)
  let phasedCause? : Option EventCause :=
    gPhasedOut.events.findSome? (fun e =>
      match e.change with
      | .rules (.permanent (.phasedOut o false)) =>
        if o.id == some sb.id then e.cause? else none
      | _ => none)
  gWbPaid.events.any (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated _ o p (.nonMana none false false false ..))) =>
        p == me && o.id == some wb.id && o.name == "Test Bauble" &&
          e.cause? == some (EventCause.gameRule .abilityActivated)
      | _ => false) &&
  incAfter.status.transformed &&
  incAfter.name == "Phyrexian" &&
  incAfter.printed.power == some (.fixed 0) &&
  incAfter.printed.toughness == some (.fixed 0) &&
  gIncTransformed.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.transformed o true)), some (.oneShotEffect _ (some sid) (some ctrl)) =>
        o.id == some inc.id && sid == inc.id && ctrl == me
      | _, _ => false) &&
  (match expiredCause?, phasedCause? with
     | none, some (.oneShotEffect (some _) (some sid) (some ctrl)) =>
       sid == h.id && ctrl == me
     | _, _ => false)

end Mtg.Engine.EventTests
