import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/- Phase 13: CR 734.1 action-level mana-ability / library irreversibility &
`ProposalCheckpoint` batch-pause replay parity, mid-resolution cast reversal
continuations & deferred `PostCastCleanup`, interactive CR 614.1c / 614.12
as-enters choices without `StatusChange`, pausing `replaceUntap` / Saga
`replaceCountersPutChoice`, pain-land `DamageEvent.dealt`, CR 903.3 commander
zone-change persistence, CR 800.4d `leftGame` waiting-trigger cleanup, delayed
spell-copy / combat-Treasure / reflexive `WaitingTrigger` routing, pre-move
`PlayerEvent.revealed`, declined hand-or-library search shuffle, and
departed-source `lastKnownBefore?` LKI + Step 4 audits. -/
namespace Part2eG1

private def opp : PlayerId := ⟨1⟩

private def bigSorceryDef : CardDef := {
  name := "Phase13 Five-Mana Sorcery"
  manaCost := ManaCost.ofGeneric 5
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

-- `ProposalCheckpoint` batch-pause replay parity + pain-land `DamageEvent.dealt` (group 5):
private def painLandDef : CardDef := {
  name := "Phase13 Pain Land"
  types := #[.land]
  activatedAbilities := #[
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
    ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .red, .colored .white]) (.const 1)) (damageYou := 1)
  ]
}

-- 2. Mid-resolution cast reversal continuations & deferred `PostCastCleanup`.
private def impossibleRemDef : CardDef := {
  name := "Phase13 Impossible Removal"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := {
    targets := .creature
    body := Instruction.destroy (.target 0)
  } }
}

private def freeDrawDef : CardDef := {
  name := "Phase13 Free Draw"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def pickRepl (pred : ReplacementEffectKind → Bool) (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p cs =>
    match cs.find? (fun c => pred c.kind) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

-- 7. CR 800.4d `leftGame` waiting-trigger cleanup via single writer `applyPlayerEvent`.
private def threeCfg : StartConfig := {
  seats := #[
    { name := "Chandra", deck := testRedDeck },
    { name := "Nissa", deck := testGreenDeck },
    { name := "Liliana", deck := testRedDeck }
  ]
  format := .constructed
  seed := 3
  startingPlayer := some 0
}

private def gThree0 :=
  match Start.start threeCfg with
  | .ok g => keepOpeningHands g 12
  | .error e => panic! e

-- Continuation resumption (`finishResolutionChoice`) across activation cost-pick reversal
-- (`beginActivationPayment` / `afterTargetsChosen`) and `chooseCastFromLooked`
-- (`beginResolutionCastTargets` illegal mode/target, synchronous cast, and decline):
private def mkSeqFrame (g : Game) (gain : Nat) : Game :=
  (g.change (.pushContinuationFrame {})).change (.pushTask (.interp {
    ctx := { controller := me }
    queue := #[Instruction.gainLifeFixed gain]
    stack := #[]
  }))

private def sacArtEngineDef : CardDef := {
  name := "Phase13 Sac Artifact Engine"
  types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .artifact]))]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

private def tapTwoTargetedDef : CardDef := {
  name := "Phase13 Tap Two Targeted Engine"
  types := #[.creature]
  subtypes := #[.artificer]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])]
    effect := {
      targets := .player
      body := Instruction.gainLifeFixed 1
    }
  }]
}

private def sacOtherActDef : CardDef := {
  name := "Phase13 Sac Other Engine"
  types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

-- Activation and spell costs that pause on `Pending.chooseReplacement` chain
-- `.receivePriority caster` outside open continuations (checking SBAs, putting
-- waiting triggers on the stack, and preserving non-active activator/caster
-- priority per CR 117.3c) and chain `.finishResolutionChoice` when `interpWait?`,
-- `pendingMayCastFromExile`, or an outer `pendingReplacement` is open:
private def headHuntDef : CardDef :=
  { bear with name := "Phase13 Head Hunt", staticAbilities := #[.exileOppDeathCreateWolf] }

private def zeroToughDef : CardDef :=
  { bear with name := "Phase13 Zero Tough", power := some (.fixed 0), toughness := some (.fixed 0) }

private def sacSpellDef : CardDef := {
  name := "Phase13 Altar Bolt"
  manaCost := ManaCost.empty
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
}

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 13 guard failed: {label}"


#guard
  -- 8. Delayed spell-copy, combat-Treasure `matchTriggers`, & reflexive `WaitingTrigger` routing.
  let gDt0 :=
    let g := insertObject miniAfterDraw freeDrawDef me (.hand me)
    let (g, dtCause1) := g.allocDelayedCause (some me)
    let g := g.registerDelayedTrigger { controller := me, kind := .copyNextInstantSorceryThisTurn none, cause := dtCause1 }
    let (g, dtCause2) := g.allocDelayedCause (some me)
    g.registerDelayedTrigger { controller := me, kind := .copyNextInstantSorceryThisTurn (some (none, 2)), cause := dtCause2 }
  let dtSpellH := ((gDt0.player me).hand.filter (fun id => (gDt0.object! id).name == "Phase13 Free Draw"))[0]!
  let handPreDt := (gDt0.player me).hand.size
  let gDtCast := mustApply gDt0 me (.cast dtSpellH)
  let gDtStacked := mustApply gDtCast me (.stackTriggers #[0, 1])
  -- Stack has [original, trig1, trig2]: resolve trig2 -> copy1, resolve copy1, resolve trig1 -> copy2, resolve copy2, resolve original!
  let gDtResolved := gDtStacked.resolveTop.resolveTop.resolveTop.resolveTop.resolveTop
  let dtEventsOk :=
    gDtResolved.delayedTriggers.isEmpty &&
    (gDtResolved.player me).hand.size == handPreDt - 1 + 3 &&
    gDtResolved.events.any (fun e => match e.change with | .rules (.delayedTrigger (.consumed _)) => true | _ => false) &&
    gDtResolved.events.any (fun e => match e.change with | .rules (.stackObject (.copied ..)) => true | _ => false) &&
    Game.replayEvents gDtResolved.events == gDtResolved
  -- Unconsumed delayed spell-copy expires at cleanup (`DelayedTriggerEvent.expired`).
  let gDtExp :=
    let (g, c) := miniAfterDraw.allocDelayedCause (some me)
    let g := g.registerDelayedTrigger { controller := me, kind := .copyNextInstantSorceryThisTurn, cause := c }
    g.clearTurnActivations
  let dtExpireOk :=
    gDtExp.delayedTriggers.isEmpty &&
    gDtExp.events.any (fun e => match e.change with | .rules (.delayedTrigger (.expired _)) => true | _ => false) &&
    Game.replayEvents gDtExp.events == gDtExp
  -- Combat-damage Treasure separation: `combatDamageCreatesTreasureUntilEot` (1 Treasure on player only)
  -- vs Reaver Cleaver `equippedGetsTrampleAndCombatTreasures` (`that many` Treasures on player/planeswalker).
  let bigBear : CardDef := creature "Phase13 Big Bear" ManaCost.empty #[.bear] 3 3
  let cleaverDef : CardDef := {
    name := "Phase13 Cleaver"
    types := #[.artifact]
    subtypes := #[.equipment]
    staticAbilities := #[.equippedGetsTrampleAndCombatTreasures 1 1]
  }
  let gTrOne :=
    let g := addPermanent miniAfterDraw bigBear me me
    let bid := (g.battlefield.filter (·.name == "Phase13 Big Bear"))[0]!.id
    let g := g.createEffect (.combatDamageCreatesTreasureUntilEot bid)
    let g := g.markAttacking bid (some (.player opp))
    let g := g.record (GameEvent.combatDamageAssigned g.turnNumber true #[{ source := bid, toPlayer := 3 }])
    (g.dealAssignedCombatDamage.receivePriority me).resolveTop
  let gTrCleaver :=
    let g := addPermanent (addPermanent miniAfterDraw bigBear me me) cleaverDef me me
    let bearPerm := (g.battlefield.filter (·.name == "Phase13 Big Bear"))[0]!
    let cleaverPerm := (g.battlefield.filter (·.name == "Phase13 Cleaver"))[0]!
    let g := g.attachSourceTo cleaverPerm bearPerm
    let armed := (g.battlefield.filter (·.name == "Phase13 Big Bear"))[0]!
    let g := g.markAttacking armed.id (some (.player opp))
    let g := g.record (GameEvent.combatDamageAssigned g.turnNumber true #[{ source := armed.id, toPlayer := 4 }])
    (g.dealAssignedCombatDamage.receivePriority me).resolveTop
  let treasureRoutingOk :=
    gTrOne.countSubtype me .treasure == 1 &&
    gTrCleaver.countSubtype me .treasure == 4 &&
    Game.replayEvents gTrOne.events == gTrOne &&
    Game.replayEvents gTrCleaver.events == gTrCleaver &&
    dtEventsOk && dtExpireOk
  mustHold "treasureRoutingOk" treasureRoutingOk

#guard
  -- 9. Pre-move `PlayerEvent.revealed` & declined hand-or-library search shuffle.
  let preRevIdx := miniAfterDraw.events.size
  let (gRevLib, hits, _) :=
    miniAfterDraw.revealUntilCards me (fun o => o.printed.isLand) 1 (cause := some testCause)
  let revSlice := gRevLib.events.extract preRevIdx gRevLib.events.size
  let preMoveRevealOk :=
    !hits.isEmpty &&
    revSlice.any (fun e => match e.change with | .rules (.player (.revealed p ids)) => p == me && !ids.isEmpty | _ => false) &&
    !revSlice.any (fun e => match e.change with | .rules (.zone _) => true | _ => false) &&
    Game.replayEvents gRevLib.events == gRevLib
  let gSearch0 :=
    let g := insertObject (insertObject miniAfterDraw bear me (.hand me)) bear me (.library me)
    g.beginLibrarySearch me (·.isCreature) "creature card" (.battlefield false) (alsoHand := true)
  let preSearchDecIdx := gSearch0.events.size
  let gSearchDeclined :=
    let g1 := mustApply (mustApply gSearch0 me .accept) me .decline
    match g1.pending with
    | .resolveRandom (.shuffleLibrary p) => mustApply g1 p (.supplyOrder #[])
    | _ => g1
  let decSlice := gSearchDeclined.events.extract preSearchDecIdx gSearchDeclined.events.size
  let searchDeclineOk :=
    decSlice.any (fun e => match e.change with | .rules (.player (.searched p _ _)) => p == me | _ => false) &&
    decSlice.any (fun e => match e.change with | .rules (.player (.shuffled p _)) => p == me | _ => false) &&
    Game.replayEvents gSearchDeclined.events == gSearchDeclined &&
    preMoveRevealOk
  mustHold "searchDeclineOk" searchDeclineOk

#guard
  -- 10. Departed-source `lastKnownBefore?` LKI & Step 4 audits (`effectiveMaxHandSize` timestamps,
  --     filter-scoped Layer 2 control expiration).
  let lethalLifelinker : CardDef := {
    (creature "Phase13 Lifelinker" ManaCost.empty #[.vampire] 1 1) with
    keywords := #[Keyword.lifelink, Keyword.deathtouch]
  }
  let toughBlocker : CardDef := creature "Phase13 Wall" ManaCost.empty #[.wall] 0 5
  let gLki0 := addPermanent (addPermanent miniAfterDraw lethalLifelinker me me) toughBlocker opp opp
  let vamp := (gLki0.battlefield.filter (·.name == "Phase13 Lifelinker"))[0]!
  let wall := (gLki0.battlefield.filter (·.name == "Phase13 Wall"))[0]!
  -- Vampire leaves battlefield BEFORE its 1 damage resolves: LKI preserves lifelink + deathtouch!
  let (gLkiLeft, _) := gLki0.move vamp.id .exile none (cause := some testCause)
  let vampLki? := gLkiLeft.lastKnownBefore? vamp.id
  let gLkiDmg :=
    (gLkiLeft.dealDamageToPermanent wall 1 (source := vampLki?) (cause := some testCause)).checkSBA
  -- CR 616.1 damage replacement choices on a departed source whose lifelink + deathtouch were
  -- granted on the battlefield (so `followMoved` to the graveyard card would drop them):
  let gLkiChoiceBase :=
    let g := addPermanent (addPermanent miniAfterDraw bear me me) toughBlocker opp opp
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.createEffect
      (.keywordsUntilEot bid (#[Keyword.lifelink, Keyword.deathtouch]))
      (cause := some testCause)
    let (g, _) := g.move bid (.graveyard me) none (cause := some testCause)
    let g := g.createEffect
      (.replacement { id := { kind := .noncombatDamagePlusOne, grantor := some ⟨8991⟩ },
                      affectedPlayer := opp, kind := .addNoncombatDamage none 1 } .untilEndOfTurn)
    let g := g.createEffect
      (.replacement { id := { kind := .equippedDealsDoubleDamage, grantor := some ⟨8992⟩ },
                      affectedPlayer := opp, kind := .multiplyDamage none 2 } .untilEndOfTurn)
    (g, bid)
  let depSrc? := gLkiChoiceBase.1.damageSourceById? gLkiChoiceBase.2
  let depSnap? := gLkiChoiceBase.1.lastKnownBefore? gLkiChoiceBase.2
  let wallChoiceObj := (gLkiChoiceBase.1.battlefield.filter (·.name == "Phase13 Wall"))[0]!
  -- (a) `dealDamageToPlayer` paused on `.chooseReplacement`: `(1 + 1) * 2 = 4` damage + 4 lifelink.
  let gChoicePlPaused :=
    gLkiChoiceBase.1.dealDamageToPlayer opp 1 (source := depSrc?) (cause := some testCause)
  let gChoicePlDone :=
    pickRepl (fun | .noncombatDamagePlusOne => true | _ => false) gChoicePlPaused
  -- (b) `dealDamageFrom` paused on `.chooseReplacement`: 4 damage (< 5 toughness) kills 0/5 wall via
  --     departed LKI deathtouch AND gains 4 life via departed LKI lifelink.
  let gChoiceFromPaused :=
    gLkiChoiceBase.1.dealDamageFrom bear.name wallChoiceObj 1 (source := depSrc?) (cause := some testCause)
  let gChoiceFromDone :=
    (pickRepl (fun | .noncombatDamagePlusOne => true | _ => false) gChoiceFromPaused).checkSBA
  -- (c) `markDamageOn` paused on `.chooseReplacement`: kills 0/5 wall via departed LKI deathtouch.
  let gChoiceMarkPaused :=
    gLkiChoiceBase.1.markDamageOn wallChoiceObj 1 "hit" (source := depSnap?) (cause := some testCause)
  let gChoiceMarkDone :=
    (pickRepl (fun | .noncombatDamagePlusOne => true | _ => false) gChoiceMarkPaused).checkSBA
  -- (d) `dealDamageToPlayers` across two opponents in `gThree0` with competing replacements:
  let gChoiceMulti0 :=
    let g := addPermanent gThree0 bear ⟨0⟩ ⟨0⟩
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.createEffect
      (.keywordsUntilEot bid #[Keyword.lifelink]) (cause := some testCause)
    let (g, _) := g.move bid (.graveyard ⟨0⟩) none (cause := some testCause)
    let g := g.createEffect
      (.replacement { id := { kind := .noncombatDamagePlusOne, grantor := some ⟨8993⟩ },
                      affectedPlayer := ⟨1⟩, kind := .addNoncombatDamage none 1 } .untilEndOfTurn)
    let g := g.createEffect
      (.replacement { id := { kind := .equippedDealsDoubleDamage, grantor := some ⟨8994⟩ },
                      affectedPlayer := ⟨1⟩, kind := .multiplyDamage none 2 } .untilEndOfTurn)
    (g, bid)
  let gChoiceMultiP1 :=
    gChoiceMulti0.1.dealDamageToPlayers #[⟨1⟩, ⟨2⟩] 1
      (source := gChoiceMulti0.1.damageSourceById? gChoiceMulti0.2) (cause := some testCause)
  let gChoiceMultiP2 :=
    pickRepl (fun | .noncombatDamagePlusOne => true | _ => false) gChoiceMultiP1
  let gChoiceMultiDone :=
    pickRepl (fun | .noncombatDamagePlusOne => true | _ => false) gChoiceMultiP2
  let lkiOk :=
    vampLki?.isSome &&
    (gLkiDmg.player me).life == 21 &&
    (gLkiDmg.findObject? wall.id).isNone &&
    Game.replayEvents gLkiDmg.events == gLkiDmg &&
    (match gChoicePlPaused.pending with | .chooseReplacement p cs => p == opp && cs.size == 2 | _ => false) &&
    (gChoicePlDone.player opp).life == 16 &&
    (gChoicePlDone.player me).life == 24 &&
    (match gChoiceFromPaused.pending with | .chooseReplacement p cs => p == opp && cs.size == 2 | _ => false) &&
    (gChoiceFromDone.findObject? wallChoiceObj.id).isNone &&
    (gChoiceFromDone.player me).life == 24 &&
    (match gChoiceMarkPaused.pending with | .chooseReplacement p cs => p == opp && cs.size == 2 | _ => false) &&
    (gChoiceMarkDone.findObject? wallChoiceObj.id).isNone &&
    (gChoiceMultiDone.player ⟨1⟩).life == 16 &&
    (gChoiceMultiDone.player ⟨2⟩).life == 16 &&
    (gChoiceMultiDone.player ⟨0⟩).life == 28 &&
    [gChoicePlDone, gChoiceFromDone, gChoiceMarkDone, gChoiceMultiDone].all
      (fun g => Game.replayEvents g.events == g)
  mustHold "lkiOk" lkiOk

#guard
  -- CR 613.7a `effectiveMaxHandSize` timestamp ordering:
  let noMaxDef : CardDef := {
    name := "Phase13 Reliquary"
    types := #[.artifact]
    staticAbilities := #[.noMaximumHandSize]
  }
  let capTwoDef : CardDef := {
    name := "Phase13 Cursed Rack"
    types := #[.artifact]
    staticAbilities := #[.maximumHandSize 2]
  }
  let gHsCapLast := addPermanent (addPermanent miniAfterDraw noMaxDef me me) capTwoDef me me
  let gHsNoMaxLast := addPermanent (addPermanent miniAfterDraw capTwoDef me me) noMaxDef me me
  let maxHandTsOk :=
    gHsCapLast.effectiveMaxHandSize me == some 2 &&
    gHsNoMaxLast.effectiveMaxHandSize me == none
  -- Filter-scoped Layer 2 control effect (`ObjectScope.creaturesControlledBy`) reverts control &
  -- clears stolen ring-bearer designation on EOT expiration:
  let gFiltCtrl0 :=
    let g := addPermanent miniAfterDraw bear opp opp
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.createEffect
      (.layered (.creaturesControlledBy opp) (.control me) .untilEndOfTurn)
      (cause := some testCause)
    let g := g.setRingBearer me (some bid) (cause := some testCause)
    (g, bid)
  let preExpIdx := gFiltCtrl0.1.events.size
  let gFiltExpired := gFiltCtrl0.1.clearEOT
  let expSlice := gFiltExpired.events.extract preExpIdx gFiltExpired.events.size
  let filterCtrlExpOk :=
    gFiltCtrl0.1.controllerOf (gFiltCtrl0.1.object! gFiltCtrl0.2) == some me &&
    (gFiltCtrl0.1.player me).ringBearerId == some gFiltCtrl0.2 &&
    gFiltExpired.controllerOf (gFiltExpired.object! gFiltCtrl0.2) == some opp &&
    (gFiltExpired.player me).ringBearerId == none &&
    expSlice.any (fun e =>
      match e.change with
      | .rules (.permanent (.designation snap .ringBearer false)) =>
        snap.id == some gFiltCtrl0.2
      | _ => false) &&
    Game.replayEvents gFiltExpired.events == gFiltExpired
  let gActPayRev :=
    let g := (addPermanent miniAfterDraw sacArtEngineDef me me).createTreasureTokens me 1 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Sac Artifact Engine"))[0]!.id
    let trId := (g.battlefield.filter (·.printed.isToken))[0]!.id
    let g := mkSeqFrame g 4
    let gAct := mustApply g me (.activate engId 0)
    let gMana := mustApply gAct me (.tapForMana trId (.colored .red))
    (mustApply gMana me .pay, trId)
  let actPayRevOk :=
    gActPayRev.1.topInterp?.isNone &&
    gActPayRev.1.continuations.isEmpty &&
    (gActPayRev.1.player me).life == 24 &&
    (gActPayRev.1.findObject? gActPayRev.2).any (·.isOnBattlefield) &&
    gActPayRev.1.stack.isEmpty &&
    Game.replayEvents gActPayRev.1.events == gActPayRev.1
  mustHold "maxHandTsOk" maxHandTsOk &&
  mustHold "filterCtrlExpOk" filterCtrlExpOk &&
  mustHold "reviewRound2ContOk" actPayRevOk

#guard
  let gActTargetRev :=
    let g := (addPermanent miniAfterDraw tapTwoTargetedDef me me).createTreasureTokens me 2 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Tap Two Targeted Engine"))[0]!.id
    let tr0 := (g.battlefield.filter (·.printed.isToken))[0]!.id
    let g := mkSeqFrame g 4
    let gAct := mustApply g me (.activate engId 0)
    let gTapOne := gAct.becomeTapped (gAct.object! tr0) (cause := some testCause)
    mustApply gTapOne me (.target (.player me))
  let actTargetRevOk :=
    gActTargetRev.topInterp?.isNone &&
    gActTargetRev.continuations.isEmpty &&
    (gActTargetRev.player me).life == 24 &&
    gActTargetRev.stack.isEmpty &&
    Game.replayEvents gActTargetRev.events == gActTargetRev
  mustHold "reviewRound2ContOk" actTargetRevOk

#guard
  let impossibleModalDef : CardDef := {
    name := "Phase13 Impossible Modal"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := { body := .chooseModes { modes := #[
        { targets := .creature, body := Instruction.destroy (.target 0) },
        { targets := .creature, body := Instruction.exile (.target 0) }
      ] } }
    }
  }
  let mkTopLook1 (d : CardDef) : Game × ObjectId :=
    let g := insertObject miniAfterDraw d me (.library me)
    let cid := (g.player me).library.back!
    let g := mkSeqFrame g 3
    (g.beginMayCastFromLooked me 1 5, cid)
  -- CR 601.2b–c / 734.1 (Phase 24 item 2): a looked-at card with no legal target or no
  -- choosable mode is rejected up front by `mayCastFromLookedError`; the choice stays open
  -- and declining it finishes the ability.
  let rejectsNoTarget (g : Game) (cid : ObjectId) : Bool :=
    match g.apply me (.cast cid) with
    | .error e => mentions e "has no legal target and can't be cast"
    | .ok _ => false
  let (gLookNoTgt0, lookNoTgtId) := mkTopLook1 impossibleRemDef
  let lookNoTgtRejected := rejectsNoTarget gLookNoTgt0 lookNoTgtId
  let gLookNoTgt := mustApply gLookNoTgt0 me .decline
  let (gLookNoMode0, lookNoModeId) := mkTopLook1 impossibleModalDef
  let lookNoModeRejected := rejectsNoTarget gLookNoMode0 lookNoModeId
  let gLookNoMode := mustApply gLookNoMode0 me .decline
  let (gLookSync0, lookSyncId) := mkTopLook1 freeDrawDef
  let gLookSync := mustApply gLookSync0 me (.cast lookSyncId)
  let gLookDec := mustApply gLookSync0 me .decline
  let lookedContAllOk :=
    lookNoTgtRejected && lookNoModeRejected &&
    gLookNoTgt.topInterp?.isNone && gLookNoTgt.continuations.isEmpty &&
    (gLookNoTgt.player me).life == 23 && gLookNoTgt.stack.isEmpty &&
    gLookNoMode.topInterp?.isNone && gLookNoMode.continuations.isEmpty &&
    (gLookNoMode.player me).life == 23 && gLookNoMode.stack.isEmpty &&
    gLookSync.topInterp?.isNone && gLookSync.continuations.isEmpty &&
    (gLookSync.player me).life == 23 && gLookSync.stack.size == 1 &&
    gLookDec.topInterp?.isNone && gLookDec.continuations.isEmpty &&
    (gLookDec.player me).life == 23 && gLookDec.stack.isEmpty &&
    [gLookNoTgt, gLookNoMode, gLookSync, gLookDec].all (fun g => Game.replayEvents g.events == g)
  mustHold "reviewRound2ContOk" lookedContAllOk

#guard
  -- Successful ability activations (`becomeActivated`) preserve and resume open
  -- continuations across immediate, mana-paid, `.costPicks`, `.sacrificePermanent`,
  -- and `.crew` accept paths, while preserving CR 117.3c priority outside continuations:
  let freeActDef : CardDef := {
    name := "Phase13 Free Engine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.empty
      effect := { body := Instruction.drawFixed 1 }
    }]
  }
  let manaActDef : CardDef := {
    name := "Phase13 Mana Engine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)]
      effect := { body := Instruction.drawFixed 1 }
    }]
  }
  let crewVehDef : CardDef := {
    name := "Phase13 Crew Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    keywords := #[.crew 2]
  }
  let gFreeActPaid :=
    let g := addPermanent miniAfterDraw freeActDef me me
    let engId := (g.battlefield.filter (·.name == "Phase13 Free Engine"))[0]!.id
    mustApply (mkSeqFrame g 4) me (.activate engId 0)
  let gManaActPaid :=
    let g := (addPermanent miniAfterDraw manaActDef me me).createTreasureTokens me 1 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Mana Engine"))[0]!.id
    let trId := (g.battlefield.filter (·.printed.isToken))[0]!.id
    let g := mkSeqFrame g 4
    let g := mustApply g me (.activate engId 0)
    let g := mustApply g me (.tapForMana trId (.colored .red))
    mustApply g me .pay
  let gCostPicksPaid :=
    let g := (addPermanent miniAfterDraw sacArtEngineDef me me).createTreasureTokens me 2 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Sac Artifact Engine"))[0]!.id
    let trs := (g.battlefield.filter (·.printed.isToken)).map (·.id)
    let g := mkSeqFrame g 4
    let g := mustApply g me (.activate engId 0)
    let g := mustApply g me (.tapForMana trs[0]! (.colored .red))
    let g := mustApply g me .pay
    mustApply g me (.choosePermanents #[trs[1]!])
  let gSacOtherPaid :=
    let g := (addPermanent miniAfterDraw sacOtherActDef me me).createTreasureTokens me 1 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Sac Other Engine"))[0]!.id
    let trId := (g.battlefield.filter (·.printed.isToken))[0]!.id
    let g := mkSeqFrame g 4
    let g := mustApply g me (.activate engId 0)
    let g := mustApply g me .pay
    mustApply g me (.sacrifice trId)
  let gCrewPaid :=
    let g := addPermanent (addPermanent miniAfterDraw crewVehDef me me) tapTwoTargetedDef me me
    let vehId := (g.battlefield.filter (·.name == "Phase13 Crew Skiff"))[0]!.id
    let pilotId := (g.battlefield.filter (·.name == "Phase13 Tap Two Targeted Engine"))[0]!.id
    let g := mkSeqFrame g 4
    let g := mustApply g me (.activate vehId 0)
    mustApply g me (.choosePermanents #[pilotId])
  let gOppCrewPrio :=
    let g := addPermanent (addPermanent miniAfterDraw crewVehDef opp opp) tapTwoTargetedDef opp opp
    let g := mustApply g me .pass
    let vehId := (g.battlefield.filter (·.name == "Phase13 Crew Skiff"))[0]!.id
    let pilotId := (g.battlefield.filter (·.name == "Phase13 Tap Two Targeted Engine"))[0]!.id
    let g := mustApply g opp (.activate vehId 0)
    mustApply g opp (.choosePermanents #[pilotId])
  let paidActStates := [gFreeActPaid, gManaActPaid, gCostPicksPaid, gSacOtherPaid, gCrewPaid]
  let reviewRound3ContOk :=
    paidActStates.all (fun g =>
      g.topInterp?.isNone &&
      g.continuations.isEmpty &&
      (g.player me).life == 24 &&
      g.stack.size == 1 &&
      Game.replayEvents g.events == g) &&
    gOppCrewPrio.priority == opp &&
    gOppCrewPrio.stack.size == 1 &&
    Game.replayEvents gOppCrewPrio.events == gOppCrewPrio
  mustHold "reviewRound3ContOk" reviewRound3ContOk

#guard
  -- (a) Non-active player `opp` activates `sacOtherActDef` sacrificing a creature
  -- with competing death replacements (finality counter vs `me`'s `headHuntDef`):
  let (gOppActRepPaused, gOppActRepDone, oppZeroId) :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw sacOtherActDef opp opp) bear opp opp) headHuntDef me me
    let g := mustApply g me .pass
    let engId := (g.battlefield.filter (·.name == "Phase13 Sac Other Engine"))[0]!.id
    let sacBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some opp))[0]!.id
    let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
    let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
    let g := g.recordPutCounters sacBearId .finality 1 (some opp) (cause := some testCause)
    let g := addPermanent g zeroToughDef me me
    let zeroId := (g.battlefield.filter (·.name == "Phase13 Zero Tough"))[0]!.id
    let g := mustApply g opp (.activate engId 0)
    let g := mustApply g opp .pay
    let gPaused := mustApply g opp (.sacrifice sacBearId)
    let gDone := mustApply gPaused opp (.chooseReplacement idHead)
    (gPaused, gDone, zeroId)
  let oppActRepOk :=
    (match gOppActRepPaused.pending with | .chooseReplacement p cs => p == opp && cs.size == 2 | _ => false) &&
    gOppActRepDone.pending == .none &&
    gOppActRepDone.continuations.isEmpty &&
    gOppActRepDone.waitingTriggers.isEmpty &&
    gOppActRepDone.stack.size == 2 &&
    gOppActRepDone.priority == opp &&
    (gOppActRepDone.findObject? oppZeroId).all (!·.isOnBattlefield) &&
    Game.replayEvents gOppActRepPaused.events == gOppActRepPaused &&
    Game.replayEvents gOppActRepDone.events == gOppActRepDone
  mustHold "reviewRound4ContOk" oppActRepOk

#guard
  -- (b) Non-active player `opp` casts an instant with `additionalCostSacrificeCreature`
  -- whose sacrifice pauses on `Pending.chooseReplacement`:
  let (gOppSpellRepPaused, gOppSpellRepDone, oppSpellZeroId) :=
    let g := insertObject (addPermanent (addPermanent miniAfterDraw bear opp opp) headHuntDef me me) sacSpellDef opp (.hand opp)
    let spellCardId := (g.player opp).hand.back!
    let g := mustApply g me .pass
    let sacBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some opp))[0]!.id
    let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
    let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
    let g := g.recordPutCounters sacBearId .finality 1 (some opp) (cause := some testCause)
    let g := addPermanent g zeroToughDef me me
    let zeroId := (g.battlefield.filter (·.name == "Phase13 Zero Tough"))[0]!.id
    let g := mustApply g opp (.cast spellCardId)
    let g := mustApply g opp .pay
    let gPaused := mustApply g opp (.sacrifice sacBearId)
    let gDone := mustApply gPaused opp (.chooseReplacement idHead)
    (gPaused, gDone, zeroId)
  let oppSpellRepOk :=
    (match gOppSpellRepPaused.pending with | .chooseReplacement p cs => p == opp && cs.size == 2 | _ => false) &&
    gOppSpellRepDone.pending == .none &&
    gOppSpellRepDone.continuations.isEmpty &&
    gOppSpellRepDone.waitingTriggers.isEmpty &&
    gOppSpellRepDone.stack.size == 2 &&
    gOppSpellRepDone.priority == opp &&
    (gOppSpellRepDone.findObject? oppSpellZeroId).all (!·.isOnBattlefield) &&
    Game.replayEvents gOppSpellRepPaused.events == gOppSpellRepPaused &&
    Game.replayEvents gOppSpellRepDone.events == gOppSpellRepDone
  mustHold "reviewRound4ContOk" oppSpellRepOk

#guard
  -- (c) Doom Reigns `.mayCastUpToFromExile` + `interpWait?` across a spell
  -- sacrifice cost that pauses on `Pending.chooseReplacement`:
  let (gQueueSpellPaused, gQueueSpellDone) :=
    let g := addPermanent (addPermanent miniAfterDraw bear me me) headHuntDef opp opp
    let sacBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some me))[0]!.id
    let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
    let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
    let g := g.recordPutCounters sacBearId .finality 1 (some me) (cause := some testCause)
    let g := insertObject (insertObject g sacSpellDef me .exile) freeDrawDef me .exile
    let exSac := (g.objects.filter (fun o => o.name == "Phase13 Altar Bolt" && o.zone == .exile))[0]!.id
    let exDraw := (g.objects.filter (fun o => o.name == "Phase13 Free Draw" && o.zone == .exile))[0]!.id
    let g := (mkSeqFrame g 4).change (.pending (.resolutionChoice me (.castDuringResolution (.exileCasts #[exSac, exDraw] 2))))
    let g := mustApply g me (.choosePermanents #[exSac])
    let g := mustApply g me .pay
    let gPaused := mustApply g me (.sacrifice sacBearId)
    let gAfterFirst := mustApply gPaused me (.chooseReplacement idHead)
    let gDone := mustApply gAfterFirst me (.choosePermanents #[exDraw])
    (gPaused, gDone)
  let queueSpellRepOk :=
    (match gQueueSpellPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gQueueSpellDone.pending == .none &&
    gQueueSpellDone.pendingMayCastFromExile.isNone &&
    gQueueSpellDone.topInterp?.isNone &&
    gQueueSpellDone.continuations.isEmpty &&
    gQueueSpellDone.waitingTriggers.isEmpty &&
    (gQueueSpellDone.player me).life == 24 &&
    gQueueSpellDone.stack.size == 3 &&
    Game.replayEvents gQueueSpellPaused.events == gQueueSpellPaused &&
    Game.replayEvents gQueueSpellDone.events == gQueueSpellDone
  mustHold "reviewRound4ContOk" queueSpellRepOk

#guard
  -- (d) Activation with `.costPicks` (`sacArtEngineDef`) while both `interpWait?`
  -- and an outer `pendingReplacement` are open, and the sacrificed artifact creature
  -- pauses on `Pending.chooseReplacement`:
  let artBearDef : CardDef :=
    { bear with name := "Phase13 Clockwork Bear", types := #[.artifact, .creature] }
  let (gActOuterPaused, gActOuterDone) :=
    let g := (addPermanent (addPermanent (addPermanent miniAfterDraw sacArtEngineDef me me) artBearDef me me) headHuntDef opp opp).createTreasureTokens me 1 (cause := some testCause)
    let engId := (g.battlefield.filter (·.name == "Phase13 Sac Artifact Engine"))[0]!.id
    let artBearId := (g.battlefield.filter (·.name == "Phase13 Clockwork Bear"))[0]!.id
    let trId := (g.battlefield.filter (·.printed.isToken))[0]!.id
    let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
    let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
    let g := g.recordPutCounters artBearId .finality 1 (some me) (cause := some testCause)
    let g := (mkSeqFrame g 4).change (.pushTask (.sbaFixpoint {}))
    let g := mustApply g me (.activate engId 0)
    let g := mustApply g me (.tapForMana trId (.colored .red))
    let g := mustApply g me .pay
    let gPaused := mustApply g me (.choosePermanents #[artBearId])
    let gDone := mustApply gPaused me (.chooseReplacement idHead)
    (gPaused, gDone)
  let actOuterRepOk :=
    (match gActOuterPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gActOuterDone.pending == .none &&
    gActOuterDone.topInterp?.isNone &&
    gActOuterDone.continuations.isEmpty &&
    gActOuterDone.waitingTriggers.isEmpty &&
    (gActOuterDone.player me).life == 24 &&
    gActOuterDone.stack.size == 2 &&
    Game.replayEvents gActOuterPaused.events == gActOuterPaused &&
    Game.replayEvents gActOuterDone.events == gActOuterDone
  mustHold "reviewRound4ContOk" actOuterRepOk

end Part2eG1


end Mtg.Engine.EventTests
