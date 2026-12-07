import Mtg.Engine.Agent
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase25Item1EventAlignment

private def mkThreePlayer25i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

-- 1. CR 117.3 / 603.2c / 603.3b / 610.3 / 616.1 / 800.4a,f,h:
--    Generalized paused-batch preservation (`restorePausedBatch` for non-discard `currentBatch`)
--    and brand-new `Pending.chooseReplacement` opened inside `redirectPendingAfterLeave`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let gBase := mkThreePlayer25i1
  let leylineA : CardDef := { name := "P25i1 Leyline A", types := #[.enchantment] }
  let leylineB : CardDef := { name := "P25i1 Leyline B", types := #[.enchantment] }
  let gWithBears :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase bear p0 p0) bear p2 p2) leylineA p0 p0) leylineB p0 p0
  let b0 := (gWithBears.battlefield.filter (fun o => o.name == bear.name && o.controller == some p0))[0]!.id
  let b2 := (gWithBears.battlefield.filter (fun o => o.name == bear.name && o.controller == some p2))[0]!.id
  let leyA := (gWithBears.battlefield.filter (·.name == leylineA.name))[0]!.id
  let leyB := (gWithBears.battlefield.filter (·.name == leylineB.name))[0]!.id
  let ridExileA : ReplacementId := { kind := .exileOppDeath, object := some leyA }
  let ridExileB : ReplacementId := { kind := .exileOppDeath, object := some leyB }
  let gTwoExiles :=
    (gWithBears.createEffect
      (.replacement { id := ridExileA, source := some leyA, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some b2) false }) (cause := some testCause)).createEffect
      (.replacement { id := ridExileB, source := some leyB, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some b2) false }) (cause := some testCause)

  -- 1a. Non-discard `origBid` paused on `Pending.chooseReplacement p2`: `p1` concedes mid-batch;
  --     `leaveBid` runs independently (`leaveBid != origBid`), `origBid` is restored via `restorePausedBatch`,
  --     and once `p2` resolves the replacement choice both `b0` and `b2` share `origBid`:
  let preSacIdx := gTwoExiles.events.size
  let gPausedBatch :=
    gTwoExiles.withBatch (some testCause) fun g =>
      g.sacrificePermanentsLoop #[(p0, b0), (p2, b2)] (preBattlefield := some g.battlefield) (cause := some testCause)
  let origBid? := gPausedBatch.currentBatch.map Prod.fst
  let gAfterP1Concede := mustApply gPausedBatch p1 .concede
  let leaveEvtBatch? :=
    ((gAfterP1Concede.events.extract preSacIdx gAfterP1Concede.events.size).find? (fun e =>
      match e.change with
      | .rules (.player (.leftGame q)) => q == p1
      | _ => false)).bind (·.batch)
  let gResolvedBatch :=
    match gAfterP1Concede.pending with
    | .chooseReplacement chooser cs => mustApply gAfterP1Concede chooser (.chooseReplacement cs[0]!)
    | _ => gAfterP1Concede
  let b0MoveBatch? :=
    ((gResolvedBatch.events.extract preSacIdx gResolvedBatch.events.size).find? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield ..)) => prev.id == some b0
      | _ => false)).bind (·.batch)
  let b2MoveBatch? :=
    ((gResolvedBatch.events.extract preSacIdx gResolvedBatch.events.size).find? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield .exile ..)) => prev.id == some b2
      | _ => false)).bind (·.batch)
  let nonDiscardPausedBatchOk :=
    origBid?.isSome &&
    leaveEvtBatch?.isSome &&
    leaveEvtBatch? != origBid? &&
    gAfterP1Concede.currentBatch.map Prod.fst == origBid? &&
    (match gAfterP1Concede.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    gResolvedBatch.currentBatch.isNone &&
    gResolvedBatch.pending == .none &&
    b0MoveBatch? == origBid? &&
    b2MoveBatch? == origBid?

  -- 1b. Brand-new `Pending.chooseReplacement` opened on departure
  --     (APNAP `.sacrificeCreatures` on `p1` with `(p2, #[b2])` already chosen when `p1` concedes):
  --     batch stays paused on `Pending.chooseReplacement p2`, and once `p2` resolves it the batch
  --     closes and priority is granted to a living player:
  let gRedirAsk :=
    (gTwoExiles.chainTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p1) #[] #[(p2, #[b2])]] })).beginResolutionChoice p1
      (.chooseObjects {
        candidates := #[]
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield })
  let gRedirConcede := mustApply gRedirAsk p1 .concede
  let gRedirDone :=
    match gRedirConcede.pending with
    | .chooseReplacement chooser cs => mustApply gRedirConcede chooser (.chooseReplacement cs[0]!)
    | _ => gRedirConcede
  let redirectNewReplacementOk :=
    (match gRedirConcede.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    gRedirConcede.currentBatch.isSome &&
    gRedirDone.currentBatch.isNone &&
    gRedirDone.pending == .none &&
    !(gRedirDone.findObject? b2).any (·.isOnBattlefield) &&
    gRedirDone.stillInGame gRedirDone.priority

  mustHold "1a.nonDiscardPausedBatchOk" nonDiscardPausedBatchOk &&
  mustHold "1b.redirectNewReplacementOk" redirectNewReplacementOk &&
  mustHold "1.replay" (replayOk #[gPausedBatch, gAfterP1Concede, gResolvedBatch, gRedirConcede, gRedirDone])

-- 2. CR 400.3 / 608.2c / 614.6 / 616.1 / 701.50 / 800.4a,f–h:
--    Outer `g.pendingReplacement` preservation across `redirectPendingAfterLeave` & `commitEnteringAttackItems`,
--    `.discardChain` departure cleanup (`conniveSource`), and arrival-gated `.extrapolatePick`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := mkThreePlayer25i1

  -- 2a. `.discardChain` final-discarder departure clears `conniveSource`:
  let gConn0 := addPermanent gBase bear p0 p0
  let connBearId := (gConn0.battlefield.filter (·.name == bear.name))[0]!.id
  let gConnAsk :=
    ((gConn0.change (.pushContinuationFrame {})).changes #[
      .conniveSource (some connBearId),
      .pending (.resolutionChoice p1 (.chooseObjects {
        candidates := gConn0.discardableHandIds p1
        prompt := "discard a card"
        policy := .range 1 1 false
        defaultPick := .last 1
        action := .discardChain #[]
        acceptDiscardAlias := true }))])
  let gConnLeft := mustApply gConnAsk p1 .concede
  let discardCleanupOk :=
    gConnLeft.pending == .none &&
    gConnLeft.conniveSource.isNone &&
    gConnLeft.log.any (·.contains "No card is discarded; the conniving creature does not receive a +1/+1 counter")

  -- 2b. Outer task preserved across `redirectPendingAfterLeave` (Palantír optional choice)
  --     and `ResolutionEffects.commitEnteringAttackItems` `.card` branch:
  let palDef : CardDef := { name := "P25i1 Palantir", types := #[.artifact] }
  let gPal0 := insertObject gBase palDef p0 .battlefield (some p0) { counters := #[(.influence, 2)] }
  let palId := (gPal0.battlefield.filter (·.name == palDef.name))[0]!.id
  let p0LifeBefore := (gPal0.player p0).life
  let p0LibBefore := (gPal0.player p0).library.size
  let palOptEff : Effect := {
    targets := .opponent
    body := .optional (.target 0) none
      (Instruction.drawFixed 1)
      (.bind ⟨0⟩ (Instruction.mill (.counterCount (some .influence) .this))
        (.life (.lose (.target 0) (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))))
  }
  let gPalAsk :=
    (gPal0.chainWork (.finishPostStep (.gainLifePlayer p0 5))).applyAbilityEffect p0 palOptEff #[.player p1] (some palId)
  let gPalLeft := mustApply gPalAsk p1 .concede

  let colorCardDef : CardDef := {
    bear with
    name := "P25i1 Entering Attacker"
    staticAbilities := #[.entersTappedUnlessPayLife 2]
  }
  let gAtk0 := insertObject (gBase.beginStep .beginningOfCombat) colorCardDef p0 (.graveyard p0)
  let atkCardId := (gAtk0.player p0).graveyard.back!
  let atkLifeBefore := (gAtk0.player p0).life
  let atkItem : EnteringAttackItem :=
    .card atkCardId p0 p0 false false #[] [] .putOntoBattlefield #[.player p1]
  let gAtkPaused :=
    (gAtk0.chainWork (.finishPostStep (.gainLifePlayer p0 4))).commitEnteringAttackItems
      #[(atkItem, some (.player p1))] (some testCause)
  let gAtkDone :=
    match gAtkPaused.pending with
    | .chooseReplacement chooser _ => mustApply gAtkPaused chooser .decline
    | _ => gAtkPaused

  mustHold "2a.discardCleanupOk" discardCleanupOk &&
  mustHold s!"2b.palLife:{(gPalLeft.player p0).life}!={p0LifeBefore + 5}" ((gPalLeft.player p0).life == p0LifeBefore + 5) &&
  mustHold s!"2b.palLib:{(gPalLeft.player p0).library.size}!={p0LibBefore - 2}" ((gPalLeft.player p0).library.size == p0LibBefore - 2) &&
  mustHold "2b.atkPaused" (match gAtkPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
  mustHold "2b.atkDonePending" (gAtkDone.pending == .none) &&
  mustHold s!"2b.atkDoneLife:{(gAtkDone.player p0).life}!={atkLifeBefore + 4}" ((gAtkDone.player p0).life == atkLifeBefore + 4) &&
  mustHold "2b.atkDoneBf" (gAtkDone.battlefield.any (fun o => o.name == colorCardDef.name && o.status.attacking)) &&
  mustHold "2.replay" (replayOk #[gConnLeft, gPalLeft, gAtkPaused, gAtkDone])

-- 3. CR 101.4 / 118.12a / 121.2 / 121.2c / 603.2c / 701.9b–c:
--    Simultaneous discard batching for *Thirst for Knowledge*, *Garruk, Veiled Butcher* (`garrukDiscardTwoEffect`),
--    and *Variable Chaser // Arc of Fortune* (`eachPlayerMayWheel`).
namespace Part5G8

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def discardWatcherDef : CardDef := {
  bear with
  name := "P25i1 Discard Watcher"
  triggeredAbilities := #[
    TriggeredAbility.ofPattern (.discard .any) (Instruction.gainLifeFixed 1)
      (grouping := .perPlayerInBatch)
  ]
}

-- 3b. *Garruk, Veiled Butcher* (`garrukDiscardTwoEffect`): APNAP choices collected before moving any card,
--     all 4 chosen cards discarded in one shared batch, and `controller` draws 1 card for `p1` (< 2 nonlands):
private def gGarruk0 :=
  insertObject
    (insertObject
      (insertObject
        (insertObject (addPermanent mkThreePlayer25i1 discardWatcherDef p0 p0) bear p1 (.hand p1))
        mountain p1 (.hand p1))
      bear p2 (.hand p2))
    hero p2 (.hand p2)

private def p0HandBefore := (gGarruk0.player p0).hand.size

private def p1Pick := #[
  ((gGarruk0.player p1).hand.filter (fun id => (gGarruk0.object! id).name == bear.name))[0]!,
  ((gGarruk0.player p1).hand.filter (fun id => (gGarruk0.object! id).name == mountain.name))[0]!
]

private def p2Pick := #[
  ((gGarruk0.player p2).hand.filter (fun id => (gGarruk0.object! id).name == bear.name))[0]!,
  ((gGarruk0.player p2).hand.filter (fun id => (gGarruk0.object! id).name == hero.name))[0]!
]

#guard
  -- 3a. *Thirst for Knowledge*: single `discardBatch` across two non-artifacts, `.decline` + two artifacts,
  --     and simultaneous `.choosePermanents #[art1, art2]`, firing `.playerDiscards` once in each case:
  let thirstStoneDef : CardDef := { name := "P25i1 Mind Stone", types := #[.artifact] }
  let gThirst0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject (addPermanent miniAfterDraw discardWatcherDef p0 p0) thirstStoneDef p0 (.hand p0))
          thirstStoneDef p0 (.hand p0))
        bear p0 (.hand p0))
      hero p0 (.hand p0)
  let stones := ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == thirstStoneDef.name)).extract 0 2
  let nonArts := #[
    ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == bear.name))[0]!,
    ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == hero.name))[0]!
  ]
  let runThirstSeq :=
    let g1 := gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]
    let g2 := mustApply g1 p0 (.discard nonArts[0]!)
    mustApply g2 p0 (.discard nonArts[1]!)
  let runThirstDeclineTwoArts :=
    let g1 := mustApply (gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]) p0 .decline
    let g2 := mustApply g1 p0 (.discard stones[0]!)
    mustApply g2 p0 (.discard stones[1]!)
  let runThirstSimultaneousTwoArts :=
    let g1 := gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]
    mustApply g1 p0 (.choosePermanents stones)
  let oneDiscardTrig (g : Game) : Bool :=
    let moves := (g.events.extract gThirst0.events.size g.events.size).filter (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
      | _ => false)
    g.pending == .none && g.discardBatch.isNone &&
      moves.size == 2 && moves[0]!.batch.isSome && moves[0]!.batch == moves[1]!.batch &&
      (g.waitingTriggers.size + g.stack.size) == 1
  let thirstBatchOk :=
    oneDiscardTrig runThirstSeq &&
    oneDiscardTrig runThirstDeclineTwoArts &&
    oneDiscardTrig runThirstSimultaneousTwoArts
  let gGarrukStart := gGarruk0.applyEffect p0 garrukDiscardTwoEffect #[]
  let gGarrukMid := mustApply gGarrukStart p1 (.choosePermanents p1Pick)
  let p1StillInHandMid := p1Pick.all (gGarrukMid.player p1).hand.contains
  let gGarrukDone := mustApply gGarrukMid p2 (.choosePermanents p2Pick)
  let garrukMoves := (gGarrukDone.events.extract gGarruk0.events.size gGarrukDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let garrukBatchOk :=
    p1StillInHandMid &&
    gGarrukDone.pending == .none &&
    garrukMoves.size == 4 &&
    garrukMoves[0]!.batch.isSome &&
    garrukMoves.all (fun e => e.batch == garrukMoves[0]!.batch) &&
    (gGarrukDone.player p0).hand.size == p0HandBefore + 1 &&
    (gGarrukDone.waitingTriggers.size + gGarrukDone.stack.size) == 2
  mustHold "3a.thirstBatchOk" thirstBatchOk &&
  mustHold "3.replay" (replayOk #[runThirstSeq]) &&
  mustHold "3.replay" (replayOk #[runThirstDeclineTwoArts]) &&
  mustHold "3.replay" (replayOk #[runThirstSimultaneousTwoArts]) &&
  mustHold "3b.garrukBatchOk" garrukBatchOk &&
  mustHold "3.replay" (replayOk #[gGarrukStart]) &&
  mustHold "3.replay" (replayOk #[gGarrukMid]) &&
  mustHold "3.replay" (replayOk #[gGarrukDone])

#guard
  -- 3b2. *Garruk, Veiled Butcher* across a CR 616.1 replacement pause mid-batch:
  --      draws wait until the single shared batch completes, and an opponent who concedes
  --      during the replacement pause is excluded from the end-of-batch `stillInGame` draw count:
  let gRepSrcs :=
    addPermanent
      (addPermanent gGarruk0 { name := "P25i1 Garruk Rep A", types := #[.enchantment] } p0 p0)
      { name := "P25i1 Garruk Rep B", types := #[.enchantment] } p0 p0
  let gRepA := (gRepSrcs.battlefield.filter (·.name == "P25i1 Garruk Rep A"))[0]!.id
  let gRepB := (gRepSrcs.battlefield.filter (·.name == "P25i1 Garruk Rep B"))[0]!.id
  let gGarrukRep0 :=
    (gRepSrcs.createEffect
      (.replacement { id := { kind := .exileOppDeath, object := some gRepA },
                      source := some gRepA, controller := some p0, affectedPlayer := p1,
                      kind := .exileInsteadOfGraveyard (some p1Pick[0]!) false }) (cause := some testCause)).createEffect
      (.replacement { id := { kind := .exileOppDeath, object := some gRepB },
                      source := some gRepB, controller := some p0, affectedPlayer := p1,
                      kind := .exileInsteadOfGraveyard (some p1Pick[0]!) false }) (cause := some testCause)
  let gGarrukRepStart := gGarrukRep0.applyEffect p0 garrukDiscardTwoEffect #[]
  let gGarrukRepMid := mustApply gGarrukRepStart p1 (.choosePermanents p1Pick)
  let gGarrukRepPaused := mustApply gGarrukRepMid p2 (.choosePermanents p2Pick)
  let gGarrukRepDone :=
    match gGarrukRepPaused.pending with
    | .chooseReplacement chooser cs => mustApply gGarrukRepPaused chooser (.chooseReplacement cs[0]!)
    | _ => gGarrukRepPaused
  let garrukRepMoves := (gGarrukRepDone.events.extract gGarrukRep0.events.size gGarrukRepDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) _ .discard ..)) => true
    | _ => false)
  let garrukRepPauseOk :=
    (match gGarrukRepPaused.pending with | .chooseReplacement q _ => q == p1 | _ => false) &&
    gGarrukRepPaused.currentBatch.isSome &&
    (gGarrukRepPaused.player p0).hand.size == p0HandBefore &&
    gGarrukRepDone.pending == .none &&
    gGarrukRepDone.currentBatch.isNone &&
    garrukRepMoves.size == 4 &&
    garrukRepMoves[0]!.batch.isSome &&
    garrukRepMoves.all (fun e => e.batch == garrukRepMoves[0]!.batch) &&
    (gGarrukRepDone.player p0).hand.size == p0HandBefore + 1
  let gGarrukRepLeave := mustApply gGarrukRepPaused p1 .concede
  let garrukRepLeaveOk :=
    gGarrukRepLeave.pending == .none &&
    gGarrukRepLeave.currentBatch.isNone &&
    (gGarrukRepLeave.player p0).hand.size == p0HandBefore
  mustHold "3b2.garrukRepPauseOk" garrukRepPauseOk &&
  mustHold "3.replay" (replayOk #[gGarrukRepDone]) &&
  mustHold "3b2.garrukRepLeaveOk" garrukRepLeaveOk &&
  mustHold "3.replay" (replayOk #[gGarrukRepPaused]) &&
  mustHold "3.replay" (replayOk #[gGarrukRepLeave])

#guard
  -- 3c. *Variable Chaser // Arc of Fortune* (`eachPlayerMayWheel`): APNAP yes/no choices collected before
  --     discarding all accepting players' hands in one shared batch, followed by individual CR 121.2 draws:
  let gWheel0 := addPermanent mkThreePlayer25i1 discardWatcherDef p0 p0
  let p0HandPreWheel := (gWheel0.player p0).hand
  let wheel2Eff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (Instruction.may (.stepPlayers ⟨0⟩) none
        (.seq #[
          .moveZone (.inZones (.handOf (.stepPlayers ⟨0⟩)) .anyObject) .graveyard .discard {},
          Instruction.drawFixed 2 (.stepPlayers ⟨0⟩)
        ]))
  }
  let gWheelAsk0 := gWheel0.applyEffect p0 wheel2Eff #[]
  let gWheelAsk1 := mustApply gWheelAsk0 p0 .accept
  let p0IntactDuringChoices := (gWheelAsk1.player p0).hand == p0HandPreWheel
  let gWheelAsk2 := mustApply gWheelAsk1 p1 .decline
  let gWheelDone := mustApply gWheelAsk2 p2 .accept
  let wheelMoves := (gWheelDone.events.extract gWheel0.events.size gWheelDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let wheelDraws := (gWheelDone.events.extract gWheel0.events.size gWheelDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw ..) ..)) => true
    | _ => false)
  let wheelBatchOk :=
    p0IntactDuringChoices &&
    gWheelDone.pending == .none &&
    !wheelMoves.isEmpty &&
    wheelMoves[0]!.batch.isSome &&
    wheelMoves.all (fun e => e.batch == wheelMoves[0]!.batch) &&
    wheelDraws.size == 4 &&
    wheelDraws.all (fun e => e.batch != wheelMoves[0]!.batch) &&
    (gWheelDone.player p0).hand.size == 2 &&
    (gWheelDone.player p2).hand.size == 2 &&
    gWheelDone.log.any (·.contains "keeps their hand") &&
    (gWheelDone.waitingTriggers.size + gWheelDone.stack.size) == 2
  mustHold "3c.wheelBatchOk" wheelBatchOk &&
  mustHold "3.replay" (replayOk #[gWheelAsk0]) &&
  mustHold "3.replay" (replayOk #[gWheelAsk1]) &&
  mustHold "3.replay" (replayOk #[gWheelAsk2]) &&
  mustHold "3.replay" (replayOk #[gWheelDone])

end Part5G8

end Phase25Item1EventAlignment

section Phase25Item2EventAlignment

-- 1. Multi-target / multi-slot target announcement & castability legality:
--    `.upToTwoCreaturesTotalMvAtMost` announcement cap, `.twoNonlandsSharingType` lookahead,
--    and `effectHasEnoughTargets` across cast / mode / trigger / resolution-cast entry points.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mvCapSpell : CardDef := {
    name := "P25i2 Cap Grab"
    types := #[.sorcery]
    spellAbility := some {
      effect := { targets := .upToTwoCreaturesTotalMvAtMost 3 }
    }
  }
  let oneMvCub : CardDef := {
    name := "P25i2 Cub"
    manaCost := { symbols := #[.colored .green] }
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gMv, mvCapObj) :=
    (addPermanent (addPermanent (addPermanent g0 grizzlyBears p0 p0) grizzlyBears p1 p1) oneMvCub p0 p0).allocObject
      mvCapSpell p0 (.hand p0)
  let bears := gMv.battlefield.filter (·.name == grizzlyBears.name)
  let cubId := (gMv.battlefield.filter (·.name == "P25i2 Cub"))[0]!.id
  let gMvProp := mustApply gMv p0 (.cast mvCapObj.id)
  let mvOverRejected :=
    (gMvProp.announceTargetChoices p0
      #[(Target.permanent bears[0]!.id, none), (Target.permanent bears[1]!.id, none)]).toOption.isNone
  let gMvOk :=
    match gMvProp.announceTargetChoices p0
        #[(Target.permanent bears[0]!.id, none), (Target.permanent cubId, none)] with
    | .ok g' => g'
    | .error e => panic! e

  let shareSpell : CardDef := {
    name := "P25i2 Share"
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .twoNonlandsSharingType } }
  }
  let artA : CardDef := { name := "P25i2 Art A", types := #[.artifact] }
  let artB : CardDef := { name := "P25i2 Art B", types := #[.artifact] }
  let loneEnch : CardDef := { name := "P25i2 Ench", types := #[.enchantment] }
  let (gSh, shareObj) :=
    (addPermanent (addPermanent (addPermanent g0 artA p0 p0) artB p0 p0) loneEnch p0 p0).allocObject
      shareSpell p0 (.hand p0)
  let artAId := (gSh.battlefield.filter (·.name == "P25i2 Art A"))[0]!.id
  let artBId := (gSh.battlefield.filter (·.name == "P25i2 Art B"))[0]!.id
  let enchId := (gSh.battlefield.filter (·.name == "P25i2 Ench"))[0]!.id
  let gShProp := mustApply gSh p0 (.cast shareObj.id)
  let slot0 := gShProp.legalProposedTargets p0 (gShProp.object! gShProp.stack.back!.objectId)
  let (validPairOk, gShOk) :=
    match gShProp.announceTargets p0 #[.permanent artAId, .permanent artBId] with
    | .ok g' => (true, g')
    | .error _ => (false, gShProp)
  let invalidPairRejected :=
    match gShProp.announceTargets p0 #[.permanent artAId, .permanent enchId] with
    | .error _ => true
    | .ok _ => false
  let lookaheadOk :=
    slot0.contains (.permanent artAId) &&
    slot0.contains (.permanent artBId) &&
    !slot0.contains (.permanent enchId) &&
    validPairOk &&
    invalidPairRejected

  -- Trigger mode and resolution-cast `effectHasEnoughTargets`:
  let twoArtEff : Effect := { targets := .twoArtifactsYouControl }
  let gOneArt := addPermanent g0 artA p0 p0
  let oneArtObj := (gOneArt.battlefield.filter (·.name == "P25i2 Art A"))[0]!
  let trigNotChoosable := !gOneArt.triggerModeChoosable p0 oneArtObj twoArtEff
  let twoArtSpell : CardDef := { name := "P25i2 Dual Art", types := #[.sorcery], spellAbility := some { effect := twoArtEff }}
  let (gOneArtHand, twoArtCard) := gOneArt.allocObject twoArtSpell p0 (.hand p0)
  let twoArtCardId := twoArtCard.id
  let gResReversed := gOneArtHand.castAsPartOfResolution p0 twoArtCardId
  let resCastReversedOk :=
    !gOneArtHand.canCastFrontFace p0 (gOneArtHand.object! twoArtCardId) &&
    gResReversed.proposedSpell.isNone &&
    gResReversed.stack.isEmpty &&
    (gResReversed.object! twoArtCardId).zone == .hand p0

  mustHold "1.mvCap" (mvOverRejected && gMvOk.stack.back!.targets.size == 2) &&
  mustHold "1.lookahead" lookaheadOk &&
  mustHold "1.enoughTargets" (trigNotChoosable && resCastReversedOk) &&
  mustHold "1.replay" (replayOk #[gMvProp, gMvOk, gShProp, gShOk, gResReversed])

-- 2. CR 118.9a,c alternative-cost exclusivity, `actualCastManaValue`, and `payLifeEqualManaValue`
--    resolution casts (including `{X}` updating `payLife` via `ProposalChange.payLife`) without
--    leaking onto `withoutManaCost := true` casts.
#guard
  let p0 : PlayerId := ⟨0⟩
  let xSpell : CardDef := {
    name := "P25i2 X Drain"
    manaCost := { symbols := #[.x, .colored .black] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let fixedThreeMv : CardDef := {
    name := "P25i2 Three Drop"
    manaCost := { symbols := #[.generic 2, .colored .blue] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gHand0, xCard) := g0.allocObject xSpell p0 (.hand p0)
  let (gHand, threeCard) := gHand0.allocObject fixedThreeMv p0 (.hand p0)
  let xId := xCard.id
  let threeId := threeCard.id
  let lifePerm : PlayPermission := { player := p0, payLifeEqualManaValue := true }
  let gPerm :=
    (gHand.createEffect (.playPermission xId lifePerm) (cause := some testCause)).createEffect
      (.playPermission threeId lifePerm) (cause := some testCause)

  -- 2a. `withoutManaCost := true` resolution cast ignores unrelated `payLifeEqualManaValue` permission:
  let gFreeRes := gPerm.castAsPartOfResolution p0 threeId (withoutManaCost := true)
  let freeNoLifeLeak :=
    (gFreeRes.player p0).life == 20 &&
    gFreeRes.stack.size == 1 &&
    gFreeRes.proposedSpell.isNone

  -- 2b. `withoutManaCost := false` resolution cast with `payLifeEqualManaValue` pays 3 life for MV 3,
  --     and `{X}{B}` forces X=0 (CR 107.3b / Ruling 153) paying 1 life:
  let gLifeThreeProp := gPerm.castAsPartOfResolution p0 threeId (withoutManaCost := false)
  let gLifeThreePaid := mustApply gLifeThreeProp p0 .pay
  let gLifeXProp := gPerm.castAsPartOfResolution p0 xId (withoutManaCost := false)
  let gLifeXPaid := mustApply gLifeXProp p0 .pay
  let lifePermOk :=
    gLifeThreeProp.proposedSpell.any (·.payLife == 3) &&
    (gLifeThreePaid.player p0).life == 17 &&
    gLifeXProp.proposedSpell.any (·.payLife == 1) &&
    (gLifeXPaid.player p0).life == 19

  -- 2c. CR 119.4 / 601.1a / 608.2g: player at 2 life cannot pay 3 life for MV 3 spell via
  --     `payLifeEqualManaValue` (reversing cleanly to exile on `.pay`), while `castAsPartOfResolution
  --     (withoutManaCost := false)` skips the unpayable life grant (`payLife == 0`) for `{2}{U}`:
  let (gExLife0, threeExCard) := (gPerm.setLifeTotal p0 2).allocObject fixedThreeMv p0 .exile none
  let gExLife :=
    gExLife0.createEffect (.permission (some p0) (.playFromExile threeExCard.id lifePerm) .indefinite)
      (cause := some testCause)
  let gExLifeProp := mustApply gExLife p0 (.cast threeExCard.id)
  let gExLifeRejected := mustApply gExLifeProp p0 .pay
  let gLowLife := gPerm.setLifeTotal p0 2
  let gLowResProp := gLowLife.castAsPartOfResolution p0 threeId (withoutManaCost := false)
  let gLowRejected := mustApply gLowResProp p0 .pay
  let lowLifeRejectedOk :=
    gExLifeProp.proposedSpell.any (·.payLife == 3) &&
    gExLifeRejected.stack.isEmpty &&
    (gExLifeRejected.object! threeExCard.id).zone == .exile &&
    (gExLifeRejected.player p0).life == 2 &&
    gLowResProp.proposedSpell.any (·.payLife == 0) &&
    gLowRejected.stack.isEmpty &&
    (gLowRejected.object! threeId).zone == .hand p0 &&
    (gLowRejected.player p0).life == 2

  mustHold "2a.freeNoLifeLeak" freeNoLifeLeak &&
  mustHold "2b.lifePermOk" lifePermOk &&
  mustHold "2c.lowLifeRejectedOk" lowLifeRejectedOk &&
  mustHold "2.replay" (replayOk #[
    gFreeRes, gLifeThreeProp, gLifeThreePaid, gLifeXProp, gLifeXPaid,
    gExLifeProp, gExLifeRejected, gLowResProp, gLowRejected
  ])

-- 3. CR 734.1 proposal-checkpoint ordering & upfront `mayCast*` checks:
--    - reversing an unpayable/targetless Cascade cast restores `Pending.resolutionChoice p0 (.mayCastCascade ...)`
--      with `postCastCleanup == none` and card still in `.exile`;
--    - `defaultChoiceAction` declines uncastable Cascade hits cleanly;
--    - `mayCastFromLookedError` rejects under `splitSecondOnStack` (CR 702.61a);
--    - `.mayCastUpToFromExile` preserves `left` on an illegal pick (mandatory sacrifice unpayable / prohibited).
#guard
  let p0 : PlayerId := ⟨0⟩
  let needCreatureTarget : CardDef := {
    name := "P25i2 Target Creature Spell"
    manaCost := { symbols := #[.colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .creature, body := Instruction.drawFixed 1 } }
  }
  let sacCostSpell : CardDef := {
    name := "P25i2 Sac Creature Spell"
    manaCost := { symbols := #[.colored .black] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let drawSpell : CardDef := {
    name := "P25i2 Clean Draw"
    manaCost := { symbols := #[.colored .blue] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let samutGrant : CardDef := {
    name := "P25i2 Samut"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gEx0, hitCard) := g0.allocObject needCreatureTarget p0 .exile none
  let (gEx1, otherEx) := gEx0.allocObject drawSpell p0 .exile none
  let (gEx2, sacEx) := gEx1.allocObject sacCostSpell p0 .exile none

  -- 3a. Cascade on targetless `hitCard`: `defaultChoiceAction` declines and accepting rejects upfront;
  --     accepting an unpayable kicker Cascade hit and failing `.pay` reverses cleanly back to the Cascade prompt!
  let cascChoice : ResolutionChoice := .castDuringResolution {
    eligible := #[hitCard.id]
    withoutPaying := true
    acceptSingle := true
    cleanup := .bottomExiledRandom p0 #[otherEx.id]
    prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
  }
  let gCascPrompt := gEx2.change (.pending (.resolutionChoice p0 cascChoice))
  let defaultDeclines :=
    match gCascPrompt.defaultChoiceAction p0 cascChoice with
    | .decline => true
    | _ => false
  let targetlessRejectedUpfront := !(gCascPrompt.apply p0 .accept).isOk
  let kickerSpell : CardDef := {
    drawSpell with
    name := "P25i2 Kicker Draw"
    keywords := #[.kicker (CostSpec.ofGeneric 5)]
  }
  let (gExKick, kickCard) := gEx2.allocObject kickerSpell p0 .exile none
  let cascKickChoice : ResolutionChoice := .castDuringResolution {
    eligible := #[kickCard.id]
    withoutPaying := true
    acceptSingle := true
    cleanup := .bottomExiledRandom p0 #[otherEx.id]
    prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
  }
  let gCascKickPrompt := gExKick.change (.pending (.resolutionChoice p0 cascKickChoice))
  let gCascAccepted :=
    mustApply (mustApply (mustApply gCascKickPrompt p0 .accept) p0 (.announceKicker true)) p0 .pay
  let cascReversedCleanly :=
    targetlessRejectedUpfront &&
    gCascAccepted.pending == Pending.resolutionChoice p0 cascKickChoice &&
    gCascAccepted.postCastCleanup.isNone &&
    gCascAccepted.continuations.isEmpty &&
    (gCascAccepted.object! kickCard.id).zone == Zone.exile

  -- 3b. `castDuringResolution (.exileCasts ..)` with `left := 2`: picking `sacEx` (no creature to sacrifice) throws upfront
  --     and preserves `left == 2`, allowing `freeEx` to still be cast without paying mana!
  let exFreeSpell : CardDef := {
    name := "P25i2 Zero Mana Draw"
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let (gEx3, freeEx) := gEx2.allocObject exFreeSpell p0 .exile none
  let exChoice : ResolutionChoice := .castDuringResolution (.exileCasts #[sacEx.id, freeEx.id] 2)
  let gUpToPrompt := (gEx3.change (.pushContinuationFrame {})).change (.pending (.resolutionChoice p0 exChoice))
  let sacPickRejected := (gUpToPrompt.apply p0 (.choosePermanents #[sacEx.id])).toOption.isNone
  let gUpToValid := mustApply gUpToPrompt p0 (.choosePermanents #[freeEx.id])
  let upToPreservedOk :=
    sacPickRejected &&
    gUpToValid.pending == Pending.resolutionChoice p0 (.castDuringResolution (.exileCasts #[sacEx.id] 1))

  -- 3c. `mayCastFromLookedError` rejects when a spell with split second is on the stack (CR 702.61a):
  let gSamut := addPermanent g0 samutGrant p0 p0
  let (gLib0, topLooked) := gSamut.allocObject drawSpell p0 (.library p0) none
  let (gLib1, ssObj) := gLib0.allocObject drawSpell p0 .stack (some p0)
  let gLibSs := gLib1.putStackEntry p0 ssObj.id
  let splitSecLookedRejected :=
    gLibSs.splitSecondOnStack && (gLibSs.mayCastFromLookedError p0 #[topLooked.id] 10 topLooked.id).isSome

  mustHold "3a.cascadeCheckpointAndDefault" (defaultDeclines && cascReversedCleanly) &&
  mustHold "3b.upToFromExileLeftPreserved" upToPreservedOk &&
  mustHold "3c.splitSecLookedRejected" splitSecLookedRejected &&
  mustHold "3.replay" (replayOk #[gCascPrompt, gCascAccepted, gUpToPrompt, gUpToValid, gLibSs])

-- 4. CR 106.6 agent/default mana restrictions across `defaultChoiceAction` and `Agent`:
--    `.cantNonartifact` mana cannot pay for a nonartifact sorcery in graveyard `castDuringResolution` / `Agent.choose`,
--    while paying cleanly for an artifact card!
#guard
  let p0 : PlayerId := ⟨0⟩
  let sorcOne : CardDef := {
    name := "P25i2 One Mana Sorc"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let artOne : CardDef := {
    name := "P25i2 One Mana Construct"
    manaCost := ManaCost.ofGeneric 1
    types := #[.artifact, .creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gGy0, sorcGy) := g0.allocObject sorcOne p0 (.graveyard p0) none
  let (gGy1, artGy) := gGy0.allocObject artOne p0 (.graveyard p0) none
  let gRestrictedPool := gGy1.addMana p0 .colorless 1 (restriction := some .cantNonartifact) (cause := some testCause)
  let mkGyChoice (ids : Array ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := ids
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
    }
  let gySorcOnly : ResolutionChoice := mkGyChoice #[sorcGy.id]
  let gyBoth : ResolutionChoice := mkGyChoice #[sorcGy.id, artGy.id]
  let defaultSorcDeclines :=
    match gRestrictedPool.defaultChoiceAction p0 gySorcOnly (forAgent := true) with
    | .decline => true
    | _ => false
  let defaultPicksArt :=
    match gRestrictedPool.defaultChoiceAction p0 gyBoth (forAgent := true) with
    | .cast cid => cid == artGy.id
    | _ => false

  let (gHandSorc, _) := gRestrictedPool.allocObject sorcOne p0 (.hand p0)
  let agentSkipsNonartifact :=
    match Agent.choose gHandSorc p0 with
    | some (.cast _) => false
    | _ => true
  let (gHandArt, artHand) := gRestrictedPool.allocObject artOne p0 (.hand p0)
  let agentCastsArtifact :=
    match Agent.choose gHandArt p0 with
    | some (.cast cid) => cid == artHand.id
    | _ => false

  mustHold "4.defaultFraManaRestrictions" (defaultSorcDeclines && defaultPicksArt) &&
  mustHold "4.agentManaRestrictions" (agentSkipsNonartifact && agentCastsArtifact) &&
  mustHold "4.replay" (replayOk #[gRestrictedPool, gHandSorc, gHandArt])

end Phase25Item2EventAlignment

end Mtg.Engine.EventTests
