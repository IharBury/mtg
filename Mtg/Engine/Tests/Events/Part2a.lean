import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/- Phase 12: CR 734.1 illegal-proposal reversal integrity, `Game.replayEvents`
fidelity from `({} : Game)`, `.exchangeControl` batch/cause & CR 701.12a–b,
second combat-damage step `TurnEvent`s (CR 510.4 / 702.7b / 500.9), Path of
Ancestry scry via `ManaUnit.source`, `matchTriggers` cast / target / Ward
triggers (CR 702.85a / 702.21a / 109.2), and `entersTappedUnlessPayLife` in the
unified CR 614.12 / 616.1 ETB replacement pipeline. -/
namespace Part2aG1

-- 1. CR 734.1 proposal reversal: zero phantom events/triggers, intact `followMoved`,
--    top-of-library exemption, `.crew` / `.zemoBoastExile` retraction, Chandra refund,
--    and CR 734.1 library-visibility irreversibility guard.
private def tapWatcherDef : CardDef := {
  name := "Phase12 Tap Watcher"
  types := #[.enchantment]
  triggeredAbilities := #[
    TriggeredAbility.ofPattern .creaturesYouControlBecomeTapped (Instruction.drawFixed 1) (grouping := .oncePerBatch),
    TriggeredAbility.ofPattern .youCastNoncreature (Instruction.drawFixed 1)]
}

private def manaDorkDef : CardDef := {
  name := "Phase12 Mana Dork"
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
  activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])]
}

private def twoGenericSorcery : CardDef := {
  name := "Phase12 Two-Mana Divination"
  manaCost := ManaCost.ofGeneric 2
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def gPropBase0 :=
  let g := addPermanent (addPermanent miniAfterDraw tapWatcherDef me me) manaDorkDef me me
  insertObject g twoGenericSorcery me (.hand me)

private def spellHandId :=
  ((gPropBase0.player me).hand.filter (fun id => (gPropBase0.object! id).name == "Phase12 Two-Mana Divination"))[0]!

private def preEvCount := gPropBase0.events.size

private def gProposed := mustApply gPropBase0 me (.cast spellHandId)

-- Top-of-library cast (Elven Chorus) reverses cleanly (`toZone == .stack` is exempted by CR 734.1)
private def chorusDef : CardDef := {
  name := "Phase12 Chorus"
  types := #[.enchantment]
  staticAbilities := #[.mayCastCreaturesFromTop]
}

private def costlyElfDef : CardDef := {
  name := "Phase12 Costly Elf"
  manaCost := ManaCost.ofGeneric 3
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

private def gTop0 :=
  let g := addPermanent miniAfterDraw chorusDef me me
  insertObject g costlyElfDef me (.library me)

private def topCardId := (gTop0.player me).library.back!

private def gTopProp := mustApply gTop0 me (.cast topCardId)

-- 4. Second combat-damage step `TurnEvent`s (CR 510.4 / 702.7b / 500.9) and derived helpers
private def fsAttackerDef : CardDef :=
  { (creature "Phase12 First Striker" ManaCost.empty #[.knight] 2 2) with
    keywords := #[Keyword.firstStrike] }

private def gCbt0 :=
  let g := addPermanent (addPermanent miniAfterDraw fsAttackerDef me me) bear me me
  let fk := (g.battlefield.filter (·.name == "Phase12 First Striker"))[0]!
  let br := (g.battlefield.filter (·.name == bear.name))[0]!
  let g := g.beginStep .beginningOfCombat
  let g := mustApply (mustApply g me .pass) opp .pass
  let g := mustApply g me (.declareAttackers #[fk.id, br.id] none #[] #[])
  let g := mustApply (mustApply g me .pass) opp .pass
  let g := mustApply g opp (.declareBlockers #[])
  g

private def fkId := (gCbt0.battlefield.filter (·.name == "Phase12 First Striker"))[0]!.id

private def gAfterFs := mustApply (mustApply gCbt0 me .pass) opp .pass

#guard
  let dorkId := (gPropBase0.battlefield.filter (·.name == "Phase12 Mana Dork"))[0]!.id
  let midReplayOk := Game.replayEvents gProposed.events == gProposed
  let gTappedDuring := mustApply gProposed me (.tapForMana dorkId (.colored .green))
  let gRev := mustApply gTappedDuring me .pay
  let postSlice := gRev.events.extract preEvCount gRev.events.size
  let noPhantomRules :=
    postSlice.all (fun e => match e.change with | .engine (.logMsg _) => true | _ => false)
  let spellRevOk :=
    midReplayOk &&
    noPhantomRules &&
    gRev.proposalCheckpoints.isEmpty &&
    gRev.proposedSpell.isNone &&
    gRev.pending == .none &&
    gRev.priority == gPropBase0.priority &&
    gRev.consecutivePasses == gPropBase0.consecutivePasses &&
    gRev.waitingTriggers.isEmpty &&
    gRev.stack.isEmpty &&
    !(gRev.object! dorkId).status.tapped &&
    !(gRev.becameTappedThisTurn dorkId) &&
    !(gRev.wasCast spellHandId) &&
    ((gRev.player me).hand.contains spellHandId) &&
    gRev.followMoved spellHandId == spellHandId &&
    gRev.nextObjectId == gPropBase0.nextObjectId &&
    gRev.nextBatchId == gPropBase0.nextBatchId &&
    Game.replayEvents gRev.events == gRev
  spellRevOk

#guard
  let gTopRev := mustApply gTopProp me .pay
  let topRevOk :=
    gTopProp.castingFromTop &&
    !gTopRev.castingFromTop &&
    (gTopRev.player me).library.back? == some topCardId &&
    gTopRev.followMoved topCardId == topCardId &&
    Game.replayEvents gTopRev.events == gTopRev
  -- `.crew` and `.zemoBoastExile` non-`ProposedSpell` activation declines retract cleanly
  let boatDef : CardDef := {
    name := "Phase12 Boat"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.crew 2]
  }
  let gCrew0 := addPermanent (addPermanent miniAfterDraw boatDef me me) grizzlyBears me me
  let boatId := (gCrew0.battlefield.filter (·.name == "Phase12 Boat"))[0]!.id
  let crewPilotId := (gCrew0.battlefield.filter (·.name == "Grizzly Bears"))[0]!.id
  let gCrewAsk := mustApply gCrew0 me (.activate boatId 0)
  let crewPayableDeclineBlocked := !(gCrewAsk.apply me .decline).isOk
  let gCrewUnpayable := gCrewAsk.becomeTapped (gCrewAsk.object! crewPilotId)
  let gCrewDec := mustApply gCrewUnpayable me .decline
  let crewRevOk :=
    crewPayableDeclineBlocked &&
    gCrewDec.stack.isEmpty &&
    gCrewDec.proposedSpell.isNone &&
    gCrewDec.nextObjectId == gCrew0.nextObjectId &&
    Game.replayEvents gCrewDec.events == gCrewDec
  topRevOk &&
  crewRevOk

#guard
  let zemoDef : CardDef := {
    name := "Phase12 Zemo"
    types := #[.creature]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    activatedAbilities := #[ActivatedAbility.zemoBoastAbility]
  }
  let heavyBlackCard : CardDef := {
    name := "Phase12 Fifteen Black"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let gZemo0 :=
    let g := addPermanent miniAfterDraw zemoDef me me
    let g := insertObject g heavyBlackCard me (.graveyard me)
    let z := (g.battlefield.filter (·.name == "Phase12 Zemo"))[0]!
    g.record (GameEvent.attacked g.turnNumber me (g.snapshot z) opp)
  let zemoId := (gZemo0.battlefield.filter (·.name == "Phase12 Zemo"))[0]!.id
  let hvyId := (gZemo0.objects.filter (·.name == "Phase12 Fifteen Black"))[0]!.id
  let gZemoAsk := mustApply gZemo0 me (.activate zemoId 0)
  let zemoPayableDeclineBlocked := !(gZemoAsk.apply me .decline).isOk
  let (gZemoUnpayable, _) := gZemoAsk.move hvyId .exile none
  let gZemoDec := mustApply gZemoUnpayable me .decline
  let zemoRevOk :=
    zemoPayableDeclineBlocked &&
    gZemoDec.stack.isEmpty &&
    gZemoDec.proposedSpell.isNone &&
    gZemoDec.nextObjectId == gZemo0.nextObjectId &&
    Game.replayEvents gZemoDec.events == gZemoDec
  -- Chandra `castExiledAsAbilityResolves`: targeted exiled spell reversed restores mana & `.mayCastExiledElseDamage`
  let chandraChoice (boltExId : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[boltExId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
      prompt := "may cast a spell, or decline"
    }
  let gChandra0 :=
    let g := insertObject miniAfterDraw lightningBolt me .exile
    let g := g.addMana me (.colored .red) 1
    let boltExId := (g.objects.filter (fun o => o.name == "Lightning Bolt" && o.zone == .exile))[0]!.id
    g.change (.pending (.resolutionChoice me (chandraChoice boltExId)))
  let boltExId := (gChandra0.objects.filter (fun o => o.name == "Lightning Bolt" && o.zone == .exile))[0]!.id
  let gChandraProp := mustApply gChandra0 me (.cast boltExId)
  let gChandraRev := gChandraProp.reverseProposedSpell
  let chandraRevOk :=
    gChandraRev.pending == .resolutionChoice me (chandraChoice boltExId) &&
    (gChandraRev.player me).manaPool.red == 1 &&
    (gChandraRev.object! boltExId).zone == .exile &&
    gChandraRev.followMoved boltExId == boltExId &&
    Game.replayEvents gChandraRev.events == gChandraRev
  zemoRevOk &&
  chandraRevOk

#guard
  -- CR 734.1–734.2 library-event preservation: reversing an illegal cast still
  -- reverses the spell and restores priority, undoing hand reveals while
  -- keeping mill, library shuffle, and library-card reveal events.
  let handCardId := (gProposed.player me).hand[0]!
  let topLibId := (gProposed.player me).library.back!
  let libCardId := (gProposed.player me).library[0]!
  let shuffledOrder := (gProposed.player me).library.reverse
  let gHandRev :=
    (gProposed.record (GameEvent.revealed gProposed.turnNumber me #[handCardId]
      (cause := some (.gameRule .spellCast)))).reverseProposedSpell
  let gMillRev := (gProposed.mill me 1).reverseProposedSpell
  let gShuffleRev :=
    (gProposed.record (GameEvent.shuffled gProposed.turnNumber me shuffledOrder
      (cause := some (.gameRule .spellCast)))).reverseProposedSpell
  let gLibRevealRev :=
    (gProposed.record (GameEvent.revealed gProposed.turnNumber me #[libCardId]
      (cause := some (.gameRule .spellCast)))).reverseProposedSpell
  let baseRestored (g : Game) : Bool :=
    g.proposalCheckpoints.isEmpty &&
    g.proposedSpell.isNone &&
    g.stack.isEmpty &&
    g.priority == me &&
    (g.player me).hand.contains spellHandId
  let hasRevealOf (g : Game) (cid : ObjectId) : Bool :=
    (g.events.extract preEvCount g.events.size).any (fun e =>
      match e.change with
      | .rules (.player (.revealed p ids)) => p == me && ids == #[cid]
      | _ => false)
  let hasAnyRevealAfter (startIdx : Nat) (g : Game) : Bool :=
    (g.events.extract startIdx g.events.size).any (fun e =>
      match e.change with
      | .rules (.player (.revealed ..)) => true
      | _ => false)
  -- Chronological zone-at-reveal checks (CR 734.1):
  -- (i) Graveyard reveal of a card that is only *later* put into a library (even
  --     reusing the same `ObjectId` so `g.objects` ends with it in `.library`) is undone.
  let gPropGy0 := insertObject gPropBase0 bear me (.graveyard me)
  let gyCardId := (gPropGy0.player me).graveyard.back!
  let preGyEv := gPropGy0.events.size
  let gGyThenLibRev :=
    let g := mustApply gPropGy0 me (.cast spellHandId)
    let g := g.record (GameEvent.revealed g.turnNumber me #[gyCardId]
      (cause := some (.gameRule .spellCast)))
    let gySnap := g.snapshot (g.object! gyCardId)
    let libAfterSnap : EventObject := { gySnap with id := some gyCardId, zone := .library me }
    let g := g.record (GameEvent.moved g.turnNumber gySnap (.graveyard me) (.library me)
      (after := some libAfterSnap) (libraryPosition := some .top) (cause := .gameRule .spellCast))
    g.reverseProposedSpell
  -- (ii) Card that started in `.library`, moved to `.hand` earlier in the slice,
  --      and was then revealed is NOT kept as a library reveal.
  let gDrawnThenRev :=
    let g := gProposed.draw me 1
    let drawnHandId := (g.player me).hand.back!
    let g := g.record (GameEvent.revealed g.turnNumber me #[topLibId, drawnHandId]
      (cause := some (.gameRule .spellCast)))
    g.reverseProposedSpell
  -- (iii) Top-of-library spell (`.library -> .stack`) revealed after moving to `.stack`
  --       is NOT kept as a library reveal.
  let preTopEv := gTop0.events.size
  let topStackId := gTopProp.stack.back!.objectId
  let gTopStackRev :=
    (gTopProp.record (GameEvent.revealed gTopProp.turnNumber me #[topCardId, topStackId]
      (cause := some (.gameRule .spellCast)))).reverseProposedSpell
  -- (iv) Card moved into `.library` by an earlier kept move and *then* revealed IS kept.
  let (gPutLibMid, putLibId) :=
    gProposed.move handCardId (.library me) none (libraryPosition := some .top)
      (cause := some (.gameRule .spellCast))
  let gPutLibThenRev :=
    (gPutLibMid.record (GameEvent.revealed gPutLibMid.turnNumber me #[putLibId]
      (cause := some (.gameRule .spellCast)))).reverseProposedSpell
  let chronoRevealOk :=
    !hasAnyRevealAfter preGyEv gGyThenLibRev &&
    (gGyThenLibRev.player me).library.contains gyCardId &&
    Game.replayEvents gGyThenLibRev.events == gGyThenLibRev &&
    !hasAnyRevealAfter preEvCount gDrawnThenRev &&
    Game.replayEvents gDrawnThenRev.events == gDrawnThenRev &&
    !hasAnyRevealAfter preTopEv gTopStackRev &&
    (gTopStackRev.player me).library.back? == some topCardId &&
    Game.replayEvents gTopStackRev.events == gTopStackRev &&
    hasRevealOf gPutLibThenRev putLibId &&
    Game.replayEvents gPutLibThenRev.events == gPutLibThenRev
  let libGuardOk :=
    baseRestored gHandRev &&
    !hasRevealOf gHandRev handCardId &&
    Game.replayEvents gHandRev.events == gHandRev &&
    baseRestored gMillRev &&
    (gMillRev.object! (gMillRev.followMoved topLibId)).zone == .graveyard me &&
    (gMillRev.player me).graveyard.size == (gPropBase0.player me).graveyard.size + 1 &&
    Game.replayEvents gMillRev.events == gMillRev &&
    baseRestored gShuffleRev &&
    (gShuffleRev.player me).library == shuffledOrder &&
    Game.replayEvents gShuffleRev.events == gShuffleRev &&
    baseRestored gLibRevealRev &&
    hasRevealOf gLibRevealRev libCardId &&
    Game.replayEvents gLibRevealRev.events == gLibRevealRev &&
    chronoRevealOk
  libGuardOk

#guard
  -- Failed may-cast (split second on stack) clears caller `proposalCheckpoint`,
  -- and a subsequent `castAsPartOfResolution` takes its own fresh checkpoint
  -- rather than truncating back across events recorded in between.
  let splitSecondGranter : CardDef := {
    name := "Phase12 Split Granter"
    types := #[.enchantment]
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let targetCreatureSorcery : CardDef := {
    name := "Phase12 Impossible Removal"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      targets := .creature
      body := Instruction.destroy (.target 0)
    } }
  }
  let gMayCastCkpt :=
    let g := addPermanent miniAfterDraw splitSecondGranter opp opp
    let g := insertObject g lightningBolt opp (.hand opp)
    let ssHandId := ((g.player opp).hand.filter (fun id => (g.object! id).name == "Lightning Bolt"))[0]!
    let (g, ssStackId) := g.move ssHandId .stack (some opp) (verb := some .cast) (actor := some opp)
      (cause := some (.gameRule .spellCast))
    let g := g.putStackEntry opp ssStackId
    let g := insertObject g lightningBolt me (.hand me)
    let g := insertObject g targetCreatureSorcery me (.hand me)
    let boltH := ((g.player me).hand.filter (fun id => (g.object! id).name == "Lightning Bolt"))[0]!
    let remH := ((g.player me).hand.filter (fun id => (g.object! id).name == "Phase12 Impossible Removal"))[0]!
    let g := g.change (.pending (.resolutionChoice me (.castDuringResolution {
      eligible := #[boltH]
      withoutPaying := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromHandInstantOrSorcery me
    })))
    let gBlocked :=
      match g.answerResolutionChoice me (.objects #[boltH]) with
      | .ok g' => g'
      | .error _ => g
    let clearedOnFail := gBlocked.proposalCheckpoints.isEmpty
    let (gMid, _) := gBlocked.move ssStackId (.graveyard opp) none (cause := some testCause)
    let gMid := gMid.gainLife me 5
    let gSecondRev := gMid.castAsPartOfResolution me remH
    (clearedOnFail, gSecondRev, remH)
  let mayCastCkptOk :=
    gMayCastCkpt.1 &&
    gMayCastCkpt.2.1.proposalCheckpoints.isEmpty &&
    gMayCastCkpt.2.1.proposedSpell.isNone &&
    (gMayCastCkpt.2.1.player me).life == (25 : Int) &&
    ((gMayCastCkpt.2.1.player me).hand.contains gMayCastCkpt.2.2) &&
    Game.replayEvents gMayCastCkpt.2.1.events == gMayCastCkpt.2.1
  -- 2. Full-game `Game.replayEvents g.events == g` from `({} : Game)` and empty `withBatch` non-bump
  let gFull := Agent.play drawnHands 400
  let gNoopBatch := miniAfterDraw.withBatch none id
  let replayAllOk :=
    gFull.over &&
    Game.replayEvents gFull.events == gFull &&
    gNoopBatch.nextBatchId == miniAfterDraw.nextBatchId &&
    Game.replayEvents gNoopBatch.events == gNoopBatch
  mayCastCkptOk &&
  replayAllOk

#guard
  -- 3. `.exchangeControl` single-batch / single-cause & CR 701.12a–b guards
  let gExBase := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero opp opp)
  let exBear := (gExBase.battlefield.filter (·.name == bear.name))[0]!
  let exHero := (gExBase.battlefield.filter (·.name == hero.name))[0]!
  let exEffect : Effect := {
    targets := (TargetSpec.creature.append .creature)
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.exchangeControl (.target 1)))
  }
  let gExDone :=
    gExBase.withResolvingContext (some exBear.id) me (fun g =>
      g.applyEffect me exEffect #[Target.permanent exBear.id, Target.permanent exHero.id]
        (sourceId := some exBear.id))
  let isCtrlEffectCreated (e : GameEvent) : Bool :=
    match e.change with
    | .rules (.continuousEffect (.created _ (.layered _ (.control _) _))) => true
    | _ => false
  let ctrlEvents := gExDone.events.filter isCtrlEffectCreated
  let gExSame :=
    let gSame0 := quiet (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
    let b1 := (gSame0.battlefield.filter (·.name == bear.name))[0]!
    let h1 := (gSame0.battlefield.filter (·.name == hero.name))[0]!
    gSame0.applyEffect me exEffect #[Target.permanent b1.id, Target.permanent h1.id]
  let gExLost :=
    let gLost0 := quiet (gExBase.record (GameEvent.playerLost gExBase.turnNumber opp .conceded))
    gLost0.applyEffect me exEffect #[Target.permanent exBear.id, Target.permanent exHero.id]
  let gExMissing :=
    gExBase.applyEffect me exEffect #[Target.permanent exBear.id, Target.permanent ⟨99999⟩]
  let hasNoCtrlChange (g : Game) : Bool :=
    !g.events.any isCtrlEffectCreated
  -- Ring-bearer designation on BOTH exchanged permanents shares the exchange's
  -- single `BatchId` and resolved `.oneShotEffect (some eid)` cause (not `.staticAbility`).
  let gExRbInit := addPermanent (addPermanent miniAfterDraw bear me me) hero opp opp
  let exRbBear := (gExRbInit.battlefield.filter (·.name == bear.name))[0]!
  let exRbHero := (gExRbInit.battlefield.filter (·.name == hero.name))[0]!
  let gExRb0 :=
    let g := gExRbInit.setRingBearer me (some exRbBear.id) (cause := some testCause)
    g.setRingBearer opp (some exRbHero.id) (cause := some testCause)
  let preExRbIdx := gExRb0.events.size
  let gExRbDone :=
    gExRb0.withResolvingContext (some exRbBear.id) me (fun g =>
      g.applyEffect me exEffect #[Target.permanent exRbBear.id, Target.permanent exRbHero.id]
        (sourceId := some exRbBear.id))
  let exRbSlice := gExRbDone.events.extract preExRbIdx gExRbDone.events.size
  let exRbRules := exRbSlice.filter (fun e =>
    match e.change with
    | .rules (.permanent (.designation _ .ringBearer false))
    | .rules (.continuousEffect (.created _ (.layered _ (.control _) _))) => true
    | _ => false)
  let exRbCauseOk :=
    exRbRules.size == 4 &&
    exRbRules.all (fun e => e.batch == exRbRules[0]!.batch && e.cause? == exRbRules[0]!.cause?) &&
    (match exRbRules[0]!.cause? with
     | some (.oneShotEffect (some _) (some src) (some ctrl)) => src == exRbBear.id && ctrl == me
     | _ => false) &&
    Game.replayEvents gExRbDone.events == gExRbDone
  let exchangeAllOk :=
    ctrlEvents.size == 2 &&
    ctrlEvents[0]!.batch == ctrlEvents[1]!.batch &&
    ctrlEvents[0]!.cause? == ctrlEvents[1]!.cause? &&
    (match ctrlEvents[0]!.cause? with | some (.oneShotEffect (some _) _ _) => true | _ => false) &&
    gExDone.controllerOf (gExDone.object! exBear.id) == some opp &&
    gExDone.controllerOf (gExDone.object! exHero.id) == some me &&
    exRbCauseOk &&
    hasNoCtrlChange gExSame &&
    hasNoCtrlChange gExLost &&
    hasNoCtrlChange gExMissing
  exchangeAllOk

#guard
  -- Also check replacement pause mid-first-strike keeps derived flags `false`
  let gCbtPause0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw fsAttackerDef me me) bear me me) hero opp opp
    let fk := (g.battlefield.filter (·.name == "Phase12 First Striker"))[0]!
    let br := (g.battlefield.filter (·.name == bear.name))[0]!
    let blk := (g.battlefield.filter (·.name == hero.name))[0]!
    let g := g.recordPutCounters blk.id .shield 1 (some opp) (cause := some testCause)
    let g := g.createEffect
      (.prevention { id := { kind := .preventAllDamageToPermanent, object := some blk.id },
                     affectedPlayer := opp, kind := .preventAllDamageToPermanent blk.id } .untilEndOfTurn)
    let g := g.beginStep .beginningOfCombat
    let g := mustApply (mustApply g me .pass) opp .pass
    let g := mustApply g me (.declareAttackers #[fk.id, br.id] none #[] #[])
    let g := mustApply (mustApply g me .pass) opp .pass
    let g := mustApply g opp (.declareBlockers #[(blk.id, fk.id)])
    mustApply (mustApply g me .pass) opp .pass
  let pauseFlagsOk :=
    (match gCbtPause0.pending with | .chooseReplacement .. => true | _ => false) &&
    !gCbtPause0.firstStrikeDamageDone &&
    !gCbtPause0.pendingRegularCombatDamage &&
    gCbtPause0.firstStrikeAssignedThisCombat.isEmpty &&
    Game.replayEvents gCbtPause0.events == gCbtPause0
  -- Normal two-step combat progression through `Turns.advanceStep`
  let preFsOk :=
    !gCbt0.firstStrikeDamageDone &&
    !gCbt0.pendingRegularCombatDamage &&
    gCbt0.firstStrikeAssignedThisCombat.isEmpty
  let afterFsOk :=
    gAfterFs.step == .combatDamage &&
    gAfterFs.firstStrikeDamageDone &&
    gAfterFs.pendingRegularCombatDamage &&
    gAfterFs.firstStrikeAssignedThisCombat == #[fkId] &&
    (gAfterFs.player opp).life == 18 &&
    gAfterFs.events.any (fun e =>
      match e.change with
      | .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)) => true
      | _ => false)
  pauseFlagsOk &&
  preFsOk &&
  afterFsOk

#guard
  let preSecondStepIdx := gAfterFs.events.size
  let gAfterReg := mustApply (mustApply gAfterFs me .pass) opp .pass
  let regStepSlice := gAfterReg.events.extract preSecondStepIdx gAfterReg.events.size
  let afterRegOk :=
    gAfterReg.step == .combatDamage &&
    gAfterReg.firstStrikeDamageDone &&
    !gAfterReg.pendingRegularCombatDamage &&
    gAfterReg.firstStrikeAssignedThisCombat == #[fkId] &&
    (gAfterReg.player opp).life == 16 &&
    regStepSlice.any (fun e => match e.change with | .rules (.turn (.stepEnded .combatDamage)) => true | _ => false) &&
    regStepSlice.any (fun e => match e.change with | .rules (.turn (.stepBegan .combatDamage _)) => true | _ => false) &&
    Game.replayEvents gAfterReg.events == gAfterReg
  afterRegOk

#guard
  -- 5. Path of Ancestry scry via `ManaUnit.source` (tapped during proposal, floated before proposal,
  --    and LKI when Path of Ancestry left the battlefield before `becomeCast`)
  let poaDef : CardDef := {
    name := "Phase12 Path of Ancestry"
    types := #[.land]
    staticAbilities := #[.entersTapped]
    activatedAbilities := #[ActivatedAbility.manaAbility (.colorAmong (.commanderColorIdentity .you) false)]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
  }
  let elfCmdrDef : CardDef := {
    name := "Phase12 Elf Commander"
    manaCost := ⟨#[.colored .green]⟩
    types := #[.creature]
    supertypes := #[.legendary]
    subtypes := #[.elf]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let oneGreenElf : CardDef := {
    name := "Phase12 Llanowar Scout"
    manaCost := ⟨#[.colored .green]⟩
    types := #[.creature]
    subtypes := #[.elf]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let oneGreenGoblin : CardDef := {
    name := "Phase12 Goblin Scout"
    manaCost := ⟨#[.colored .green]⟩
    types := #[.creature]
    subtypes := #[.goblin]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let ancestryBase : Game :=
    match Start.start {
      seats := #[
        { name := "Chandra", deck := testRedDeck, commanders := #[elfCmdrDef] },
        { name := "Nissa", deck := testGreenDeck }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g => passBoth (keepOpeningHands g 8)
    | .error e => panic! e
  let mkAncestryGame (spellDef : CardDef) : Game × ObjectId × ObjectId :=
    let g := addPermanent ancestryBase poaDef me me
    let poa := (g.battlefield.filter (·.name == "Phase12 Path of Ancestry"))[0]!
    let g := insertObject g spellDef me (.hand me)
    let spId := ((g.player me).hand.filter (fun id => (g.object! id).name == spellDef.name))[0]!
    (g, poa.id, spId)
  -- (a) Tapped during proposal
  let (gPoaDuring0, poaIdA, elfIdA) := mkAncestryGame oneGreenElf
  let gPoaDuring :=
    let g := mustApply gPoaDuring0 me (.cast elfIdA)
    let g := mustApply g me (.tapForMana poaIdA (.colored .green))
    mustApply g me .pay
  -- (b) Floated before proposal, Path of Ancestry destroyed before `becomeCast` (LKI resolution)
  let (gPoaLki0, poaIdB, elfIdB) := mkAncestryGame oneGreenElf
  let gPoaLki :=
    let g := mustApply gPoaLki0 me (.tapForMana poaIdB (.colored .green))
    let g := g.destroyPermanent (g.object! poaIdB)
    let g := mustApply g me (.cast elfIdB)
    mustApply g me .pay
  -- (c) Non-matching creature subtype does not scry
  let (gPoaMiss0, poaIdC, gobIdC) := mkAncestryGame oneGreenGoblin
  let gPoaMiss :=
    let g := mustApply gPoaMiss0 me (.tapForMana poaIdC (.colored .green))
    let g := mustApply g me (.cast gobIdC)
    mustApply g me .pay
  -- (d) Copy-land LKI (CR 707.2 / 608.2h): a Forest copying `poaDef` under an
  --     exception name (`"Thespian's Stage"`) scries after dying, whereas a
  --     printed `poaDef` copying a basic Forest does NOT scry after dying.
  let (gPoaCopyHit0, poaTemplateId, elfIdD) := mkAncestryGame oneGreenElf
  let gPoaCopyHit :=
    let g := addPermanent gPoaCopyHit0 forest me me
    let fstObj := (g.battlefield.filter (·.name == "Forest"))[0]!
    let g := g.createEffect (.layered (.objects #[fstObj.id]) (.copy { g.copiableValues (g.object! poaTemplateId) with name := "Thespian's Stage" }) .indefinite)
    let g := mustApply g me (.tapForMana fstObj.id (.colored .green))
    let g := g.destroyPermanent (g.object! fstObj.id)
    let g := mustApply g me (.cast elfIdD)
    mustApply g me .pay
  let (gPoaCopyMiss0, poaOverwrittenId, elfIdE) := mkAncestryGame oneGreenElf
  let gPoaCopyMiss :=
    let g := addPermanent gPoaCopyMiss0 forest me me
    let fstObj := (g.battlefield.filter (·.name == "Forest"))[0]!
    let g := g.createEffect (.layered (.objects #[poaOverwrittenId]) (.copy (g.copiableValues fstObj)) .indefinite)
    let g := mustApply g me (.tapForMana poaOverwrittenId (.colored .green))
    let g := g.destroyPermanent (g.object! poaOverwrittenId)
    let g := mustApply g me (.cast elfIdE)
    mustApply g me .pay
  -- (e) Phased-out Path of Ancestry (CR 702.26d): tapping for `{G}` and phasing out
  --     before casting the creature spell still resolves the live `.battlefield` object
  --     (`isBattlefieldObject`) and scries; a phased-out copy overwritten onto Forest does not.
  let (gPoaPhased0, poaPhasedId, elfIdF) := mkAncestryGame oneGreenElf
  let gPoaPhased :=
    let g := mustApply gPoaPhased0 me (.tapForMana poaPhasedId (.colored .green))
    let g := g.phaseOut (g.object! poaPhasedId)
    let g := mustApply g me (.cast elfIdF)
    mustApply g me .pay
  let (gPoaPhasedCopy0, poaPhasedCopyId, elfIdG) := mkAncestryGame oneGreenElf
  let gPoaPhasedCopyMiss :=
    let g := addPermanent gPoaPhasedCopy0 forest me me
    let fstObj := (g.battlefield.filter (·.name == "Forest"))[0]!
    let g := g.createEffect (.layered (.objects #[poaPhasedCopyId]) (.copy (g.copiableValues fstObj)) .indefinite)
    let g := mustApply g me (.tapForMana poaPhasedCopyId (.colored .green))
    let g := g.phaseOut (g.object! poaPhasedCopyId)
    let g := mustApply g me (.cast elfIdG)
    mustApply g me .pay
  let hasScryPendingOrQueued (g : Game) : Bool :=
    (match g.pending with | .scry p 1 1 => p == me | _ => false) ||
      g.stack.any (fun e => (g.object! e.objectId).triggeredAbility.any (fun ab =>
        ab.effect.body == Instruction.scryFixed 1))
  let ancestryAllOk :=
    hasScryPendingOrQueued gPoaDuring &&
    hasScryPendingOrQueued gPoaLki &&
    !hasScryPendingOrQueued gPoaMiss &&
    hasScryPendingOrQueued gPoaCopyHit &&
    !hasScryPendingOrQueued gPoaCopyMiss &&
    (gPoaPhased.object! poaPhasedId).status.phasedOut &&
    !(gPoaPhased.object! poaPhasedId).isOnBattlefield &&
    (gPoaPhased.object! poaPhasedId).isBattlefieldObject &&
    hasScryPendingOrQueued gPoaPhased &&
    !hasScryPendingOrQueued gPoaPhasedCopyMiss &&
    Game.replayEvents gPoaLki.events == gPoaLki &&
    Game.replayEvents gPoaCopyHit.events == gPoaCopyHit &&
    Game.replayEvents gPoaCopyMiss.events == gPoaCopyMiss &&
    Game.replayEvents gPoaPhased.events == gPoaPhased &&
    Game.replayEvents gPoaPhasedCopyMiss.events == gPoaPhasedCopyMiss
  ancestryAllOk

#guard
  -- 6. `matchTriggers`: `.onCastCascade` + CR 109.2 battlefield-doubler guard,
  --    Photon Blast Barrage `.copySourceSpellXTimes`, `.youTargetSomething` on targeted
  --    `.abilityActivated`, and Ward triggers on `WaitingTrigger` / `g.stack`.
  let doublerDef : CardDef := {
    name := "Phase12 Trigger Doubler"
    types := #[.enchantment]
    staticAbilities := #[.extraTriggerAnotherYouControl #[] #[.creature]]
  }
  let cascadeCreatureDef : CardDef := {
    name := "Phase12 Cascade Beast"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[Keyword.cascade]
  }
  let gCasc0 :=
    let g := addPermanent miniAfterDraw doublerDef me me
    let g := insertObject g cascadeCreatureDef me (.hand me)
    g.addMana me .colorless 3
  let cascId := ((gCasc0.player me).hand.filter (fun id => (gCasc0.object! id).name == "Phase12 Cascade Beast"))[0]!
  let gCascCast := mustApply (mustApply gCasc0 me (.cast cascId)) me .pay
  let cascadeStackItems := gCascCast.stack.filter (fun se =>
    (gCascCast.object! se.objectId).triggeredAbility == some .onCastCascade)
  -- Photon Blast Barrage X=2 cast trigger via `matchTriggers`
  let pbbDef : CardDef := {
    name := "Phase12 Barrage"
    manaCost := { symbols := #[.x, .colored .red, .colored .red] }
    types := #[.sorcery]
    triggeredAbilities := #[.onCastCopyThisSpellXTimes]
    spellAbility := some { effect := Effect.dealDamageToCreature 1 }
  }
  let gPbb0 :=
    let g := addPermanent miniAfterDraw bear opp opp
    let g := insertObject g pbbDef me (.hand me)
    g.addMana me (.colored .red) 4
  let pbbHandId := ((gPbb0.player me).hand.filter (fun id => (gPbb0.object! id).name == "Phase12 Barrage"))[0]!
  let oppBearPbb := (gPbb0.battlefield.filter (fun o => o.name == bear.name && gPbb0.controlledBy o opp))[0]!
  let gPbbCast :=
    let g := mustApply gPbb0 me (.cast pbbHandId)
    let g := mustApply g me (.chooseX 2)
    let g := mustApply g me (.target (.permanent oppBearPbb.id))
    mustApply g me .pay
  let pbbTriggerOnStack := gPbbCast.stack.any (fun se =>
    ((gPbbCast.object! se.objectId).triggeredAbility.map (·.effect.body)) == some (.stack (.copyStackObject .this .chosenX true)))
  -- `.youTargetSomething` on targeted `.abilityActivated`
  let youTargetTrig : TriggeredAbility := TriggeredAbility.watchYouTargetDrawOnce
  let targetWatcherDef : CardDef := {
    name := "Phase12 Target Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[youTargetTrig]
  }
  let pingerDef : CardDef := {
    name := "Phase12 Pinger"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := { targets := .creature, body := Instruction.tap .allTargets }
    }]
  }
  let gTgtAct0 :=
    addPermanent (addPermanent (addPermanent miniAfterDraw targetWatcherDef me me) pingerDef me me) bear opp opp
  let pingerId := (gTgtAct0.battlefield.filter (·.name == "Phase12 Pinger"))[0]!.id
  let oppBearTgt := (gTgtAct0.battlefield.filter (fun o => o.name == bear.name && gTgtAct0.controlledBy o opp))[0]!.id
  let gTgtAct1 :=
    let g := mustApply gTgtAct0 me (.activate pingerId 0)
    mustApply g me (.target (.permanent oppBearTgt))
  let youTargetActOk := gTgtAct1.stack.any (fun se =>
    (gTgtAct1.object! se.objectId).triggeredAbility == some youTargetTrig)
  -- Ward triggers: activated ability, triggered ability, retarget, fizzle when spell gone,
  -- decline counter cause, and uncounterable spell still prompting `.payWard`.
  let wardTwoBear : CardDef := { bear with name := "Phase12 Ward Bear", keywords := #[.ward (CostSpec.ofGeneric 2)] }
  let gWardBase := addPermanent (addPermanent miniAfterDraw pingerDef me me) wardTwoBear opp opp
  let wardBearId := (gWardBase.battlefield.filter (·.name == "Phase12 Ward Bear"))[0]!.id
  let wardPingerId := (gWardBase.battlefield.filter (·.name == "Phase12 Pinger"))[0]!.id
  -- (a) Activated ability targeting opponent's Ward creature queues Ward on stack
  let gWardAct :=
    let g := mustApply gWardBase me (.activate wardPingerId 0)
    mustApply g me (.target (.permanent wardBearId))
  let wardActOnStack := gWardAct.stack.any (fun se =>
    (gWardAct.object! se.objectId).triggeredAbility == some (.onWard (CostSpec.ofGeneric 2)))
  -- (b) Triggered ability choosing opponent's Ward creature as target queues Ward
  let etbTapTrigger : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := Instruction.tap .allTargets }
  let gWardTrig :=
    let g := gWardBase.putTriggeredAbilityOnStack me (gWardBase.object! wardPingerId) etbTapTrigger "enters"
    let g := g.promptTriggerTargetsIfNeeded
    mustApply g me (.target (.permanent wardBearId))
  let wardTrigQueued :=
    gWardTrig.stack.any (fun se => (gWardTrig.object! se.objectId).triggeredAbility == some (.onWard (CostSpec.ofGeneric 2))) ||
      gWardTrig.waitingTriggers.any (·.ability == .onWard (CostSpec.ofGeneric 2))
  -- (c) Retargeting a spell onto opponent's Ward creature queues Ward
  let gWardRetarget0 :=
    let g := addPermanent gWardBase hero opp opp
    let oppHeroId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let g := insertObject (g.addMana me (.colored .red) 1) lightningBolt me (.hand me)
    let boltId := ((g.player me).hand.filter (fun id => (g.object! id).name == "Lightning Bolt"))[0]!
    let g := mustApply g me (.cast boltId)
    let g := mustApply g me (.target (.permanent oppHeroId))
    mustApply g me .pay
  let retargetSpellId := gWardRetarget0.stack.back!.objectId
  let gWardRetarget1 :=
    mustApply (gWardRetarget0.offerSpellRetarget me retargetSpellId 0) me (.choosePermanents #[wardBearId])
  let wardRetargetQueued :=
    gWardRetarget1.stack.any (fun se => (gWardRetarget1.object! se.objectId).triggeredAbility == some (.onWard (CostSpec.ofGeneric 2))) ||
      gWardRetarget1.waitingTriggers.any (·.ability == .onWard (CostSpec.ofGeneric 2))
  -- (c2) Retargeting one slot of a copied two-target spell does not re-ward a
  --      permanent that was already targeted on the copy (CR 702.21a / 603.2).
  let twoTargetTap : CardDef := {
    name := "Phase12 Twin Frost"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := {
      targets := (TargetSpec.creature.append .creature)
      body := Instruction.tap .allTargets
    } }
  }
  let wardBear2Def : CardDef := { bear with name := "Phase12 Ward Bear Two", keywords := #[.ward (CostSpec.ofGeneric 3)] }
  let gCopyDelta :=
    let g := addPermanent (addPermanent (addPermanent gWardBase hero opp opp) bear opp opp) wardBear2Def opp opp
    let oppHeroId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let oppBearId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let wardBear2Id := (g.battlefield.filter (·.name == "Phase12 Ward Bear Two"))[0]!.id
    let g := insertObject g twoTargetTap me (.hand me)
    let twinId := ((g.player me).hand.filter (fun id => (g.object! id).name == "Phase12 Twin Frost"))[0]!
    let g := mustApply g me (.cast twinId)
    let g := mustApply g me (.target (.permanent wardBearId))
    let g := mustApply g me (.target (.permanent oppHeroId))
    -- Clear initial cast Ward trigger so we measure only the copy's retarget delta
    let g := g.change (.waitingTriggers #[])
    let origStackId := (g.stack.filter (fun se => (g.object! se.objectId).name == "Phase12 Twin Frost"))[0]!.objectId
    let gCopied := (g.copyStackSpellWithId (g.object! origStackId) me).1
    let copyId := gCopied.stack.back!.objectId
    let baseStackSize := gCopied.stack.size
    let gRetargetNonWard :=
      mustApply (gCopied.offerSpellRetarget me copyId 1) me (.choosePermanents #[oppBearId])
    let gRetargetSecondWard :=
      mustApply (gCopied.offerSpellRetarget me copyId 1) me (.choosePermanents #[wardBear2Id])
    let newTriggers (g : Game) : Array TriggeredAbility :=
      g.waitingTriggers.map (·.ability) ++
        (g.stack.extract baseStackSize g.stack.size).filterMap fun se => (g.object! se.objectId).triggeredAbility
    (newTriggers gRetargetNonWard, newTriggers gRetargetSecondWard)
  let copyRetargetDeltaOk :=
    gCopyDelta.1.isEmpty &&
    gCopyDelta.2 == #[.onWard (CostSpec.ofGeneric 3)]
  -- (d) Spell leaves stack before Ward resolves -> Ward resolves as no-op;
  --     Declining Ward counters with `.oneShotEffect` cause;
  --     Uncounterable spell still prompts `.payWard` and survives decline.
  let uncounterableBolt : CardDef :=
    { lightningBolt with name := "Phase12 Inescapable Bolt", staticAbilities := #[.spellCantBeCountered] }
  let castAtWard (spellDef : CardDef) : Game :=
    let g := insertObject (gWardBase.addMana me (.colored .red) 1) spellDef me (.hand me)
    let sid := ((g.player me).hand.filter (fun id => (g.object! id).name == spellDef.name))[0]!
    let g := mustApply g me (.cast sid)
    let g := mustApply g me (.target (.permanent wardBearId))
    mustApply g me .pay
  let gWardSpellOnStack := castAtWard lightningBolt
  let boltStackId := (gWardSpellOnStack.stack.filter (fun se => (gWardSpellOnStack.object! se.objectId).name == "Lightning Bolt"))[0]!.objectId
  let gWardSpellRemoved :=
    let (g, _) := gWardSpellOnStack.move boltStackId .exile none (cause := some testCause)
    mustApply (mustApply g me .pass) opp .pass
  let wardFizzledOk := gWardSpellRemoved.pending == .none
  let gWardDeclined :=
    let g := mustApply (mustApply gWardSpellOnStack me .pass) opp .pass
    mustApply g me .decline
  let wardCounterCauseOk := gWardDeclined.events.any (fun e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ _ .stack (.graveyard _) .counter ..)),
      some (.oneShotEffect (some _) (some src) (some ctrl)) =>
      src == wardBearId && ctrl == opp
    | _, _ => false)
  let gWardUnc :=
    let g := castAtWard uncounterableBolt
    mustApply (mustApply g me .pass) opp .pass
  let wardUncPrompted :=
    match gWardUnc.pending with
    | .payWard p _ cost _ => (p == me) && cost.soleGenericMana? == some 2
    | _ => false
  let gWardUncDeclined := mustApply gWardUnc me .decline
  let wardUncSurvived := gWardUncDeclined.stack.any (fun se =>
    (gWardUncDeclined.object! se.objectId).name == "Phase12 Inescapable Bolt")
  let triggersAllOk :=
    cascadeStackItems.size == 1 &&
    pbbTriggerOnStack &&
    youTargetActOk &&
    wardActOnStack &&
    wardTrigQueued &&
    wardRetargetQueued &&
    copyRetargetDeltaOk &&
    wardFizzledOk &&
    wardCounterCauseOk &&
    wardUncPrompted &&
    wardUncSurvived
  triggersAllOk

#guard
  -- 7. `CardDef.entersTappedUnlessPayLife` (The Black Gate) through CR 614.12 / 616.1
  let blackGateDef : CardDef := {
    name := "Phase12 Black Gate"
    supertypes := #[.legendary]
    types := #[.land]
    subtypes := #[.gate]
    staticAbilities := #[.entersTappedUnlessPayLife 3]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .black, .const 1)])]
  }
  let gBg0 := insertObject miniAfterDraw blackGateDef me (.hand me)
  let bgHandId := ((gBg0.player me).hand.filter (fun id => (gBg0.object! id).name == "Phase12 Black Gate"))[0]!
  -- (a) `playLand` accept (pays 3 life, enters untapped) vs decline (no life lost, enters tapped)
  let gBgPlay := mustApply gBg0 me (.playLand bgHandId)
  let bgPlayAsked :=
    match gBgPlay.pending with
    | .chooseReplacement p cs => p == me && cs.any (·.kind == .entersUntappedPayLife 3)
    | _ => false
  let gBgPaid := mustApply gBgPlay me .accept
  let bgPaidPerm := (gBgPaid.battlefield.filter (·.name == "Phase12 Black Gate"))[0]!
  let gBgDeclined := mustApply gBgPlay me .decline
  let bgDeclinedPerm := (gBgDeclined.battlefield.filter (·.name == "Phase12 Black Gate"))[0]!
  -- (b) Non-`playLand` `putOntoBattlefield`
  let (gBgPut, _) := gBg0.putOntoBattlefield bgHandId me (cause := some testCause)
  let bgPutAsked :=
    match gBgPut.pending with
    | .chooseReplacement p cs => p == me && cs.any (·.kind == .entersUntappedPayLife 3)
    | _ => false
  let gBgPutPaid := mustApply gBgPut me .accept
  let bgPutPerm := (gBgPutPaid.battlefield.filter (·.name == "Phase12 Black Gate"))[0]!
  -- (c) CR 616.1c copy-entry onto The Black Gate
  let gBgCopy0 :=
    let g := insertObject miniAfterDraw bear me (.hand me)
    let cid := ((g.player me).hand.filter (fun id => (g.object! id).name == bear.name))[0]!
    let g := g.createEffect
      (.replacement { id := { kind := .entersAsCopy }, affectedPlayer := me, kind := .entersAsCopy none blackGateDef } .untilEndOfTurn)
    (g.putOntoBattlefield cid me (cause := some testCause)).1
  let bgCopyAsked :=
    match gBgCopy0.pending with
    | .chooseReplacement p cs => p == me && cs.any (·.kind == .entersUntappedPayLife 3)
    | _ => false
  -- (d) Unpayable life (`lifeCantChange` or `life < 3`) auto-enters tapped without prompting
  let gBgLocked :=
    let g := gBg0.createEffect (.lifeCantChange me)
    mustApply g me (.playLand bgHandId)
  let bgLockedPerm := (gBgLocked.battlefield.filter (·.name == "Phase12 Black Gate"))[0]!
  let blackGateAllOk :=
    bgPlayAsked &&
    !bgPaidPerm.status.tapped && (gBgPaid.player me).life == 17 &&
    bgDeclinedPerm.status.tapped && (gBgDeclined.player me).life == 20 &&
    bgPutAsked && !bgPutPerm.status.tapped && (gBgPutPaid.player me).life == 17 &&
    bgCopyAsked &&
    gBgLocked.pending == .none && bgLockedPerm.status.tapped &&
    Game.replayEvents gBgPaid.events == gBgPaid &&
    Game.replayEvents gBgDeclined.events == gBgDeclined
  blackGateAllOk

end Part2aG1


end Mtg.Engine.EventTests
