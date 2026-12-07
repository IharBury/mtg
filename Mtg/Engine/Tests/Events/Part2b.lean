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
namespace Part2bG1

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
  -- 1. CR 734.1 action-level mana-ability / library irreversibility &
  --    `ProposalCheckpoint` batch-pause replay parity.
  let dorkDef : CardDef := {
    name := "Phase13 Mana Dork"
    types := #[.creature]
    subtypes := #[.elf]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])]
  }
  let filterLandDef : CardDef := {
    name := "Phase13 Filter Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.combination (.explicit #[.colored .red, .colored .white]) (.const 2))
      (cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf])]
  }
  let gAct0 :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw dorkDef me me) dorkDef me me) filterLandDef me me
    insertObject g bigSorceryDef me (.hand me)
  let dorks := gAct0.battlefield.filter (·.name == "Phase13 Mana Dork")
  let dork1Id := dorks[0]!.id
  let dork2Id := dorks[1]!.id
  let filterId := (gAct0.battlefield.filter (·.name == "Phase13 Filter Land"))[0]!.id
  let bigSpellH := ((gAct0.player me).hand.filter (fun id => (gAct0.object! id).name == "Phase13 Five-Mana Sorcery"))[0]!
  let gActProp := mustApply gAct0 me (.cast bigSpellH)
  -- Tap dork1 (upstream feeder) and dork2 (unrelated mana ability).
  let gActD1 := mustApply gActProp me (.tapForMana dork1Id (.colored .green))
  let gActD2 := mustApply gActD1 me (.tapForMana dork2Id (.colored .green))
  -- Simulate a discrete `.manaAbility (some filterId)` action that spends dork1's mana,
  -- taps `filterId`, adds `{R}{W}`, AND reveals/mills a library card inside the same action:
  -- CR 734.1 keeps the whole `filterId` mana ability AND upstream `dork1` (whose mana fed it),
  -- while reversing unrelated `dork2` and returning `bigSpellH` to hand.
  let gActRev :=
    let g := gActD2.change (.beginProposalAction (.manaAbility (some filterId)))
    let spentUnit : ManaUnit := { mana := .colored .green, source := some dork1Id }
    let g := g.record (GameEvent.manaSpent g.turnNumber me #[spentUnit] filterId
      (cause := some (.costPayment .mana me (some filterId))))
    let g := g.becomeTapped (g.object! filterId) (cause := some (.costPayment .tap me (some filterId)))
    let fSnap := g.snapshot (g.object! filterId)
    let g := g.record (GameEvent.abilityActivated g.turnNumber filterId fSnap me (.mana none))
    let g := g.record (GameEvent.manaAdded g.turnNumber me
      #[{ mana := .colored .red, source := some filterId },
        { mana := .colored .white, source := some filterId }])
    let g := g.mill me 1
    let g := g.change .endProposalAction
    mustApply g me .pay
  let actionIrrevOk :=
    gActRev.proposalCheckpoints.isEmpty &&
    gActRev.proposedSpell.isNone &&
    ((gActRev.player me).hand.contains bigSpellH) &&
    (gActRev.object! filterId).status.tapped &&
    (gActRev.object! dork1Id).status.tapped &&
    !(gActRev.object! dork2Id).status.tapped &&
    (gActRev.player me).manaPool.red == 1 &&
    (gActRev.player me).manaPool.white == 1 &&
    (gActRev.player me).manaPool.green == 0 &&
    (gActRev.player me).graveyard.size == (gAct0.player me).graveyard.size + 1 &&
    Game.replayEvents gActRev.events == gActRev
  mustHold "actionIrrevOk" actionIrrevOk

#guard
  let gPainCkpt0 :=
    let g := addPermanent miniAfterDraw painLandDef me me
    let g := insertObject g bigSorceryDef me (.hand me)
    let pid := (g.battlefield.filter (·.name == "Phase13 Pain Land"))[0]!.id
    -- Two competing damage replacements so tapping painLand pauses on `Pending.chooseReplacement`
    -- while `proposalCheckpoint` is active!
    let g := g.createEffect
      (.replacement { id := { kind := .multiplyDamage, object := some pid, player := some me, grantor := some ⟨9001⟩ },
                      affectedPlayer := me, kind := .multiplyDamage (some pid) 2 } .untilEndOfTurn)
    g.createEffect
      (.replacement { id := { kind := .addNoncombatDamage, object := some pid, player := some me, grantor := some ⟨9002⟩ },
                      affectedPlayer := me, kind := .addNoncombatDamage (some pid) 1 } .untilEndOfTurn)
  let painCkptId := (gPainCkpt0.battlefield.filter (·.name == "Phase13 Pain Land"))[0]!.id
  let painSpellH := ((gPainCkpt0.player me).hand.filter (fun id => (gPainCkpt0.object! id).name == "Phase13 Five-Mana Sorcery"))[0]!
  let gPainProp := mustApply gPainCkpt0 me (.cast painSpellH)
  let gPainPaused := mustApply gPainProp me (.tapForMana painCkptId (.colored .red))
  let painPausedAtChoice :=
    match gPainPaused.pending with
    | .chooseReplacement p cs =>
      p == me && cs.size == 2 && gPainPaused.hasProposalScope
    | _ => false
  let painMidReplayOk := Game.replayEvents gPainPaused.events == gPainPaused
  let gPainResolved :=
    match gPainPaused.pending with
    | .chooseReplacement _ cs => mustApply gPainPaused me (.chooseReplacement cs[0]!)
    | _ => gPainPaused
  let gPainRev := mustApply gPainResolved me .pay
  let batchPauseReplayOk :=
    painPausedAtChoice &&
    painMidReplayOk &&
    gPainResolved.pending == .activateManaAbilities me &&
    (gPainResolved.player me).life == 17 && -- (1 * 2) + 1 = 3 damage dealt
    Game.replayEvents gPainResolved.events == gPainResolved &&
    gPainRev.proposalCheckpoints.isEmpty &&
    !(gPainRev.object! painCkptId).status.tapped &&
    (gPainRev.player me).life == 20 &&
    ((gPainRev.player me).hand.contains painSpellH) &&
    Game.replayEvents gPainRev.events == gPainRev
  mustHold "batchPauseReplayOk" batchPauseReplayOk

#guard
  -- (a) Deferred `PostCastCleanup.lookedBottom`: library order untouched while paused on
  --     `Pending.chooseTargets`, then bottomed when `becomeCast` completes OR when
  --     `reverseProposedSpell` aborts the cast.
  let gLook0 :=
    let g := addPermanent miniAfterDraw bear opp opp
    let g := insertObject g freeDrawDef me (.library me)
    insertObject g impossibleRemDef me (.library me)
  let lookBearId := (gLook0.battlefield.filter (·.name == bear.name))[0]!.id
  let remLibId := (gLook0.player me).library.back!
  let drawLibId := (gLook0.player me).library[(gLook0.player me).library.size - 2]!
  let gLookAsk := gLook0.change (.pending (.resolutionChoice me (.castDuringResolution (.looked me #[remLibId, drawLibId] 10))))
  -- Propose targeted `remLibId`: pauses at `Pending.chooseTargets` BEFORE bottoming `drawLibId`!
  let gLookPaused := mustApply gLookAsk me (.cast remLibId)
  let lookDeferredDuringTargets :=
    gLookPaused.pending == .chooseTargets me &&
    (gLookPaused.player me).library.back? == some drawLibId &&
    Game.replayEvents gLookPaused.events == gLookPaused
  -- Branch 1: choosing legal target completes `becomeCast` and runs `PostCastCleanup.lookedBottom` on `drawLibId`.
  let gLookCast :=
    let g1 := mustApply gLookPaused me (.target (.permanent lookBearId))
    match g1.pending with
    | .resolveRandom (.orderInto ..) => mustApply g1 me (.supplyOrder #[])
    | _ => g1
  let lookPostCastBottomOk :=
    gLookCast.stack.size == 1 &&
    (gLookCast.player me).library[0]? != some drawLibId ||
      (gLookCast.object! (gLookCast.followMoved drawLibId)).zone == .library me
  let lookCastBottomed :=
    gLookCast.stack.size == 1 &&
    gLookCast.postCastCleanup.isNone &&
    (gLookCast.player me).library[0]? == some (gLookCast.followMoved drawLibId) &&
    Game.replayEvents gLookCast.events == gLookCast
  -- Branch 2: reversing the paused proposal returns `remLibId` to `.library` and restores the
  -- CR 734.1 checkpoint taken while `castDuringResolution (.looked ..)` was still open (Phase 24 item
  -- 2): nothing is bottomed and the choice is offered again.
  let gLookRev :=
    let g1 := gLookPaused.reverseProposedSpell
    match g1.pending with
    | .resolveRandom (.orderInto ..) => mustApply g1 me (.supplyOrder #[])
    | _ => g1
  let lookRevRestored :=
    gLookRev.stack.isEmpty &&
    gLookRev.postCastCleanup.isNone &&
    gLookRev.pending == .resolutionChoice me (.castDuringResolution (.looked me #[remLibId, drawLibId] 10)) &&
    (gLookRev.player me).library.back? == some remLibId &&
    lookPostCastBottomOk &&
    lookDeferredDuringTargets &&
    Game.replayEvents gLookRev.events == gLookRev
  let lookPostCastBottomOk := lookCastBottomed
  mustHold "continuationsAllOk" lookRevRestored &&
  mustHold "continuationsAllOk" lookPostCastBottomOk

#guard
  -- (b) Reversing a paused mid-resolution free cast (modal + kicker `{5}` failing `.pay`)
  --     resumes `interpWait?` (`gainLifeFixed 1`).
  let modalKickerDef : CardDef := {
    name := "Phase13 Modal Kicker"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    keywords := #[.kicker (CostSpec.ofGeneric 5)]
    spellAbility := some {
      effect := { body := .chooseModes { modes := #[
        { body := Instruction.drawFixed 1 },
        { body := Instruction.gainLifeFixed 1 }
      ] } }
    }
  }
  let gSeqRev :=
    let g := insertObject miniAfterDraw modalKickerDef me (.hand me)
    let rid := ((g.player me).hand.filter (fun id => (g.object! id).name == "Phase13 Modal Kicker"))[0]!
    let g := (g.change (.pushContinuationFrame {})).change (.pushTask (.interp {
      ctx := { controller := me }
      queue := #[Instruction.gainLifeFixed 1]
      stack := #[]
    }))
    let gPaused := g.castAsPartOfResolution me rid
    let gMode := mustApply gPaused me (.chooseMode 0)
    let gKick := mustApply gMode me (.announceKicker true)
    mustApply gKick me .pay
  let seqContOk :=
    gSeqRev.topInterp?.isNone &&
    (gSeqRev.player me).life == 21 &&
    Game.replayEvents gSeqRev.events == gSeqRev
  -- (c) Doom Reigns `castDuringResolution (.exileCasts ..)`: reversing a paused first exiled cast restores the choice for the second!
  let gQueueRev :=
    let g := insertObject (insertObject miniAfterDraw modalKickerDef me .exile) freeDrawDef me .exile
    let exSac := (g.objects.filter (fun o => o.name == "Phase13 Modal Kicker" && o.zone == .exile))[0]!.id
    let exDraw := (g.objects.filter (fun o => o.name == "Phase13 Free Draw" && o.zone == .exile))[0]!.id
    let g := g.beginResolutionChoice me (.castDuringResolution (.exileCasts #[exSac, exDraw] 2)) "cast exiled"
    let gPaused := mustApply g me (.choosePermanents #[exSac])
    let gMode := mustApply gPaused me (.chooseMode 0)
    let gKick := mustApply gMode me (.announceKicker true)
    let gRev := mustApply gKick me .pay
    let gSecond := mustApply gRev me (.choosePermanents #[exDraw])
    let gDone := mustApply gSecond me .decline
    (gDone, exSac, exDraw)
  let queueContOk :=
    gQueueRev.1.pendingMayCastFromExile.isNone &&
    (gQueueRev.1.object! gQueueRev.2.1).zone == .exile &&
    gQueueRev.1.stack.size == 1 &&
    (gQueueRev.1.object! gQueueRev.1.stack[0]!.objectId).name == "Phase13 Free Draw" &&
    Game.replayEvents gQueueRev.1.events == gQueueRev.1
  mustHold "continuationsAllOk" seqContOk &&
  mustHold "continuationsAllOk" queueContOk

#guard
  -- 3. Interactive CR 614.1c / 614.12 as-enters choices & `StatusChange` removal.
  let roomDef : CardDef := {
    name := "Phase13 Room of Refuge"
    types := #[.land]
    staticAbilities := #[.entersTappedChooseColor]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .chosenColorOnSource (.const 1))]
  }
  let partyDef : CardDef := {
    name := "Phase13 Unexpected Party"
    types := #[.enchantment]
    staticAbilities := #[.asEntersChooseCreatureType]
  }
  let gollumDef : CardDef := {
    name := "Phase13 Gollum"
    types := #[.creature]
    subtypes := #[.halfling]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let mageDef : CardDef := {
    name := "Phase13 Meddling Mage"
    types := #[.creature]
    subtypes := #[.human, .wizard]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.asEntersChooseNonlandCardName]
  }
  let emissaryDef : CardDef := {
    name := "Phase13 Emissary"
    types := #[.creature]
    subtypes := #[.angel]
    power := some (.fixed 7)
    toughness := some (.fixed 7)
    staticAbilities := #[.asEntersChooseCardType]
  }
  let siegeDef : CardDef := {
    name := "Phase13 Windcrag Siege"
    types := #[.enchantment]
    staticAbilities := #[.asEntersChooseNamedAnchors #["Mardu", "Jeskai"]]
  }
  let mirrorDef : CardDef := {
    name := "Phase13 Cursed Mirror"
    types := #[.artifact]
    staticAbilities := #[.asEntersMayCopyCreatureHasteUntilEot]
  }
  let sanctumDef : CardDef := {
    name := "Phase13 Sanctum"
    types := #[.land]
    staticAbilities := #[.entersTappedUnlessBehold .villain]
  }
  let villainCard : CardDef :=
    creature "Phase13 Hand Villain" ManaCost.empty #[.villain] 2 2
  let putAndResolve (base : Game) (cd : CardDef) (act : Game → Game) : Game :=
    let g := insertObject base cd me (.hand me)
    let hid := ((g.player me).hand.filter (fun id => (g.object! id).name == cd.name))[0]!
    let (g1, _) := g.putOntoBattlefield hid me (cause := some testCause)
    act g1
  let gRoom := putAndResolve miniAfterDraw roomDef
    (pickRepl (fun | .asEntersChooseColor .blue => true | _ => false))
  let roomPerm := (gRoom.battlefield.filter (·.name == "Phase13 Room of Refuge"))[0]!
  let roomMoveAfterOk :=
    gRoom.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ afterSnap _ .battlefield ..)) =>
        afterSnap.id == some roomPerm.id && afterSnap.chosenColor == some .blue
      | _ => false)
  let gParty := putAndResolve miniAfterDraw partyDef (fun g => mustApply g me (.chooseName "Elf"))
  let partyPerm := (gParty.battlefield.filter (·.name == "Phase13 Unexpected Party"))[0]!
  let gGollum := putAndResolve miniAfterDraw gollumDef
    (pickRepl (fun | .asEntersChooseOdd true => true | _ => false))
  let gollumPerm := (gGollum.battlefield.filter (·.name == "Phase13 Gollum"))[0]!
  let gMage := putAndResolve miniAfterDraw mageDef (fun g => mustApply g me (.chooseName "Lightning Bolt"))
  let magePerm := (gMage.battlefield.filter (·.name == "Phase13 Meddling Mage"))[0]!
  let gEmissary := putAndResolve miniAfterDraw emissaryDef
    (pickRepl (fun | .asEntersChooseCardType .creature => true | _ => false))
  let emissaryPerm := (gEmissary.battlefield.filter (·.name == "Phase13 Emissary"))[0]!
  let gSiege := putAndResolve miniAfterDraw siegeDef
    (pickRepl (fun | .asEntersChooseAnchor "Mardu" => true | _ => false))
  let siegePerm := (gSiege.battlefield.filter (·.name == "Phase13 Windcrag Siege"))[0]!
  let gMirrorBase := addPermanent miniAfterDraw hero opp opp
  let heroOnBfId := (gMirrorBase.battlefield.filter (·.name == hero.name))[0]!.id
  let gMirrorCopy := putAndResolve gMirrorBase mirrorDef
    (pickRepl (fun | .entersAsCopyCreatureUntilEot tid => tid == heroOnBfId | _ => false))
  let gMirrorDecl := putAndResolve gMirrorBase mirrorDef
    (pickRepl (fun | .declineEntersAsCopy => true | _ => false))
  let gSanctumBase := insertObject miniAfterDraw villainCard me (.hand me)
  let villainHandId := ((gSanctumBase.player me).hand.filter (fun id => (gSanctumBase.object! id).name == "Phase13 Hand Villain"))[0]!
  let gSanctumAcc := putAndResolve gSanctumBase sanctumDef
    (pickRepl (fun | .entersUntappedBehold bid _ => bid == villainHandId | _ => false))
  let sanctumAccPerm := (gSanctumAcc.battlefield.filter (·.name == "Phase13 Sanctum"))[0]!
  let gSanctumDec := putAndResolve gSanctumBase sanctumDef
    (pickRepl (fun | .entersTappedDeclineBehold => true | _ => false))
  let sanctumDecPerm := (gSanctumDec.battlefield.filter (·.name == "Phase13 Sanctum"))[0]!
  let asEntersAllOk :=
    roomPerm.status.chosenColor == some .blue && roomMoveAfterOk &&
    partyPerm.status.chosenCreatureType == some CardSubtype.elf &&
    gollumPerm.status.chosenOdd == some true &&
    magePerm.status.chosenName == some "Lightning Bolt" &&
    emissaryPerm.status.chosenCardType == some .creature &&
    siegePerm.status.chosenAnchor == some "Mardu" &&
    (gMirrorCopy.battlefield.filter (fun o => gMirrorCopy.name o == hero.name)).size == 2 &&
    (gMirrorDecl.battlefield.filter (fun o => gMirrorDecl.name o == "Phase13 Cursed Mirror")).size == 1 &&
    !sanctumAccPerm.status.tapped &&
    gSanctumAcc.events.any (fun e =>
      match e.change with
      | .rules (.player (.revealed p ids)) => p == me && ids == #[villainHandId]
      | _ => false) &&
    sanctumDecPerm.status.tapped &&
    [gRoom, gParty, gGollum, gMage, gEmissary, gSiege, gMirrorCopy, gMirrorDecl, gSanctumAcc, gSanctumDec].all
      (fun g => Game.replayEvents g.events == g)
  mustHold "asEntersAllOk" asEntersAllOk

#guard
  -- 4. Pausing `replaceUntap` & Saga `addLoreCounters` `replaceCountersPutChoice`.
  let gUntap0 :=
    let g := addPermanent miniAfterDraw bear me me
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.becomeTapped (g.object! bid) (cause := some testCause)
    let g := g.recordPutCounters bid .stun 2 (some me) (cause := some testCause)
    g.createEffect
      (.replacement { id := { kind := .stunCounterUntap, object := some bid, grantor := some ⟨8888⟩ },
                      affectedPlayer := me, kind := .stunCounterUntap bid } .untilEndOfTurn)
  let stunBearId := (gUntap0.battlefield.filter (·.name == bear.name))[0]!.id
  let gUntapPaused := gUntap0.untapPermanent (gUntap0.object! stunBearId) (cause := some testCause)
  let untapAsked :=
    match gUntapPaused.pending with
    | .chooseReplacement p cs => p == me && cs.size == 2
    | _ => false
  let gUntapDone :=
    match gUntapPaused.pending with
    | .chooseReplacement _ cs => mustApply gUntapPaused me (.chooseReplacement cs[0]!)
    | _ => gUntapPaused
  let stunAfter := gUntapDone.object! stunBearId
  let untapReplacedCauseOk :=
    gUntapDone.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.counters (.object snap) .stun (.removed 1) _)), some (.replaced rid _) =>
        snap.id == some stunBearId && rid.kind == .stunCounterUntap
      | _, _ => false)
  -- `untapPermanent` with `duringUntapStep := true` records `PermanentEvent.untapped` (not stun removal)
  -- and respects an explicit caller `cause` while defaulting `none` to `.turnBased .untapAll`:
  let gUntapStep0 :=
    let g := addPermanent miniAfterDraw bear me me
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    (g.becomeTapped (g.object! bid) (cause := some testCause), bid)
  let preUntapStepIdx := gUntapStep0.1.events.size
  let gUntapStepDef := gUntapStep0.1.untapPermanent (gUntapStep0.1.object! gUntapStep0.2) (duringUntapStep := true)
  let gUntapStepExplicit :=
    gUntapStep0.1.untapPermanent (gUntapStep0.1.object! gUntapStep0.2)
      (duringUntapStep := true) (cause := some testCause)
  let untapStepSlice := gUntapStepDef.events.extract preUntapStepIdx gUntapStepDef.events.size
  let untapStepExplicitSlice := gUntapStepExplicit.events.extract preUntapStepIdx gUntapStepExplicit.events.size
  let untapStepFlagOk :=
    !(gUntapStepDef.object! gUntapStep0.2).status.tapped &&
    untapStepSlice.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.untapped snap)), some (.turnBased .untapAll) =>
        snap.id == some gUntapStep0.2
      | _, _ => false) &&
    !untapStepSlice.any (fun e =>
      match e.change with
      | .rules (.permanent (.counters _ .stun _ _)) => true
      | _ => false) &&
    untapStepExplicitSlice.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.untapped snap)), some c =>
        snap.id == some gUntapStep0.2 && c == testCause
      | _, _ => false) &&
    Game.replayEvents gUntapStepDef.events == gUntapStepDef &&
    Game.replayEvents gUntapStepExplicit.events == gUntapStepExplicit
  let sagaDef : CardDef := {
    name := "Phase13 Saga"
    types := #[.enchantment]
    subtypes := #[.saga]
    triggeredAbilities := #[
      TriggeredAbility.sagaChapter 1 (Effect.gainLife 1),
      TriggeredAbility.sagaChapter 2 (Effect.gainLife 1),
      TriggeredAbility.sagaChapter 3 (Effect.gainLife 1),
      TriggeredAbility.sagaChapter 4 (Effect.gainLife 1),
      TriggeredAbility.sagaChapter 5 (Effect.gainLife 1)
    ]
  }
  let gSaga0 :=
    let g := addPermanent miniAfterDraw sagaDef me me
    let sid := (g.battlefield.filter (·.name == "Phase13 Saga"))[0]!.id
    let g := g.createEffect
      (.replacement { id := { kind := .extraCounterOnPermanents, object := some sid, grantor := some ⟨8889⟩ },
                      affectedPlayer := me, kind := .modifyCountersPut (some sid) none (add := 1) (mult := 1) } .untilEndOfTurn)
    g.createEffect
      (.replacement { id := { kind := .multiplyCountersPut, object := some sid, grantor := some ⟨8890⟩ },
                      affectedPlayer := me, kind := .modifyCountersPut (some sid) none (add := 0) (mult := 2) } .untilEndOfTurn)
  let sagaId := (gSaga0.battlefield.filter (·.name == "Phase13 Saga"))[0]!.id
  let preLore := (gSaga0.object! sagaId).status.lore
  let gSagaPaused := gSaga0.addLoreCounters (gSaga0.object! sagaId) 1
  let sagaAsked :=
    match gSagaPaused.pending with
    | .chooseReplacement p cs => p == me && cs.size == 2
    | _ => false
  -- Choose `+1` first (`(1 + 1) * 2 = 4` lore counters added!).
  let gSagaDone :=
    pickRepl (fun | .extraCounterOnPermanents => true | _ => false) gSagaPaused
  let sagaReplacedCauseOk :=
    gSagaDone.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.counters (.object snap) .lore (.put 4) _)), some (.replaced ..) =>
        snap.id == some sagaId
      | _, _ => false)
  let untapAndSagaOk :=
    untapAsked && stunAfter.status.tapped && stunAfter.status.stun == 1 && untapReplacedCauseOk &&
    untapStepFlagOk &&
    Game.replayEvents gUntapDone.events == gUntapDone &&
    sagaAsked && (gSagaDone.object! sagaId).status.lore == preLore + 4 && sagaReplacedCauseOk &&
    Game.replayEvents gSagaDone.events == gSagaDone
  mustHold "untapAndSagaOk" untapAndSagaOk

#guard
  -- 5. Pain-land `DamageEvent.dealt` + prevention (CR 120.3a / 615).
  let gPainPlain0 := addPermanent miniAfterDraw painLandDef me me
  let painPlainId := (gPainPlain0.battlefield.filter (·.name == "Phase13 Pain Land"))[0]!.id
  let prePainEv := gPainPlain0.events.size
  let gPainTapped := mustApply gPainPlain0 me (.tapForMana painPlainId (.colored .red))
  let painSlice := gPainTapped.events.extract prePainEv gPainTapped.events.size
  let painDealtEventOk :=
    painSlice.any (fun e =>
      match e.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any (fun pkt =>
          pkt.recipient == .player me && pkt.amount == 1 && !pkt.combat &&
            pkt.source.id == some painPlainId)
      | _ => false) &&
    painSlice.any (fun e =>
      match e.change with
      | .rules (.life (.lost p 1 true false)) => p == me
      | _ => false)
  let gPainProt0 := gPainPlain0.createEffect (.protectionFromEverything me)
  let gPainProtTapped := mustApply gPainProt0 me (.tapForMana painPlainId (.colored .red))
  let painAllOk :=
    painDealtEventOk &&
    (gPainTapped.player me).life == 19 &&
    (gPainTapped.player me).manaPool.red == 1 &&
    (gPainProtTapped.player me).life == 20 &&
    (gPainProtTapped.player me).manaPool.red == 1 &&
    Game.replayEvents gPainTapped.events == gPainTapped &&
    Game.replayEvents gPainProtTapped.events == gPainProtTapped
  mustHold "painAllOk" painAllOk

#guard
  -- 6. CR 903.3 Commander zone-change persistence & `Start.materializeSeat`.
  let cmdDef : CardDef := {
    (creature "Phase13 Commander" (ManaCost.ofGeneric 2) #[.hero] 3 3) with
    supertypes := #[.legendary]
  }
  let cmdCfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, commanders := #[cmdDef] },
      { name := "Nissa", deck := testGreenDeck }
    ]
    format := .constructed
    seed := 7
    startingPlayer := some 0
  }
  let gCmdStart :=
    match Start.start cmdCfg with
    | .ok g => keepOpeningHands g 8
    | .error e => panic! e
  let cmdInit := (gCmdStart.objects.filter (fun o => o.name == "Phase13 Commander"))[0]!
  let (gCmd1, cmdStackId) := gCmdStart.move cmdInit.id .stack (some me) (cause := some testCause)
  let (gCmd2, cmdBfId) := gCmd1.move cmdStackId .battlefield (some me) (cause := some testCause)
  let (gCmd3, cmdGyId) := gCmd2.move cmdBfId (.graveyard me) none (cause := some testCause)
  let (gCmd4, cmdHandId) := gCmd3.move cmdGyId (.hand me) none (cause := some testCause)
  let (gCmd5, cmdLibId) := gCmd4.move cmdHandId (.library me) none (libraryPosition := some .top) (cause := some testCause)
  let (gCmd6, cmdExId) := gCmd5.move cmdLibId .exile none (cause := some testCause)
  let commanderAllOk :=
    cmdInit.zone == .command && cmdInit.isCommander &&
    (gCmd1.object! cmdStackId).isCommander &&
    (gCmd2.object! cmdBfId).isCommander &&
    (gCmd3.object! cmdGyId).isCommander &&
    (gCmd4.object! cmdHandId).isCommander &&
    (gCmd5.object! cmdLibId).isCommander &&
    (gCmd6.object! cmdExId).isCommander &&
    Game.replayEvents gCmd6.events == gCmd6
  let gThreeQueued :=
    let g := gThree0.putReflexiveTrigger ⟨0⟩ none { body := Instruction.drawFixed 1 } (deferToPriority := true)
    g.putReflexiveTrigger ⟨1⟩ none { body := Instruction.drawFixed 1 } (deferToPriority := true)
  let gThreeConceded := gThreeQueued.concede ⟨0⟩
  -- Simultaneous SBA / leaving-caused reflexive triggers (Head of the Hunt, CR 800.4d):
  -- when player `⟨0⟩` loses the game in the same SBA sweep where an opponent's creature dies
  -- under `⟨0⟩`'s Head of the Hunt (or when `putReflexiveTrigger` runs after `⟨0⟩` left),
  -- no `waitingTriggers` controlled by `⟨0⟩` remain or are enqueued.
  let headTestDef : CardDef := {
    bear with
    name := "Phase13 Head of the Hunt"
    staticAbilities := #[.exileOppDeathCreateWolf]
  }
  let gThreeSba0 :=
    let g := addPermanent (addPermanent gThree0 headTestDef ⟨0⟩ ⟨0⟩) bear ⟨1⟩ ⟨1⟩
    let oppBear := (g.battlefield.filter (fun o => o.name == bear.name && o.owner == ⟨1⟩))[0]!
    let g := g.markDamageOn oppBear 2 "lethal" (cause := some testCause)
    g.loseLife ⟨0⟩ 20 (cause := some testCause)
  let gThreeSbaDone :=
    (gThreeSba0.checkSBA).putReflexiveTrigger ⟨0⟩ none
      { body := Instruction.drawFixed 1 } (deferToPriority := true)
  let leftGameTriggersOk :=
    gThreeQueued.waitingTriggers.size == 2 &&
    !gThreeConceded.over &&
    !gThreeConceded.waitingTriggers.any (·.controller == ⟨0⟩) &&
    (gThreeConceded.waitingTriggers.any (·.controller == ⟨1⟩) ||
      gThreeConceded.stack.any (·.controller == ⟨1⟩)) &&
    Game.replayEvents gThreeConceded.events == gThreeConceded &&
    (gThreeSbaDone.player ⟨0⟩).leftTheGame &&
    !gThreeSbaDone.waitingTriggers.any (·.controller == ⟨0⟩) &&
    Game.replayEvents gThreeSbaDone.events == gThreeSbaDone
  mustHold "commanderAllOk" commanderAllOk &&
  mustHold "leftGameTriggersOk" leftGameTriggersOk


end Part2bG1

end Mtg.Engine.EventTests
