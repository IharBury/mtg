import Mtg.Engine.Agent
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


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
        TriggeredAbility.ofPattern .youPutLoyaltyCounters (Instruction.drawFixed 1) (grouping := .perSourceInBatch),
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
