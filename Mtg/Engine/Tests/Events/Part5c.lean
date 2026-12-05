import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


private def mkSixSeatThreeTeams26i1 (seed : UInt64 := 2611) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "Ajani", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "Gideon", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

/-! ### Phase 27 Item 1: Non-replacement `inDepSpan` & `cleanupRemappedLeavingId`,
multi-departure `popOuter` accumulation, stack-ability `representedByCard` ownership,
`!g.stillInGame` CR 800.4 guards, and `ResolutionChoices` accept-cast `outerPendingReplacements` stashing -/
section Phase27Item1EventAlignment

-- 1. CR 104.3a / 610.3 / 704.3 / 734.1 / 800.4a:
--    Non-replacement `inDepSpan` preservation of CR 800.4a control-loss exiles, CR 610.3
--    linked-exile returns, post-departure SBAs, and `depReplacementPending` cost payments
--    across `reverseToProposalCheckpointCore?`, plus `cleanupRemappedLeavingId` continuous-effect
--    and prepared-copy cleanup and `applyKeptEvent` `.unattached` / `.designation` remapping.
namespace Part5G34

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := mkThreePlayer27i1 2712

private def rggSpellDef : CardDef := {
  name := "P27i1 RGG Spell"
  manaCost := ⟨#[.colored .red, .colored .green, .colored .green]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def shockLandDef : CardDef := {
  name := "P27i1 Shock Land"
  types := #[.land]
  subtypes := #[.mountain, .forest]
  staticAbilities := #[.entersTappedUnlessPayLife 2]
}

private def treasureCardDef : CardDef := {
  name := "P27i1 Lotus Petal"
  types := #[.artifact]
  activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor]
  subFaces := #[{
    kind := .prepare
    name := "P27i1 Prepared Bolt"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }
  }]
}

private def equipDef : CardDef := {
  name := "P27i1 Sword"
  types := #[.artifact]
  subtypes := #[.equipment]
}

-- `p1` owns `jailer` (holding `p2`'s `shockLandDef` in linked exile), `p2` owns `stolenBear`
-- controlled by `p1` via a Layer-2 control effect, and `p0` controls `p1`-owned `treas` (which
-- also has `.whileSourceOnBattlefield`, `.untilSourceLeaves`, `.whileSourceHasCounter`, `.cantUntap`,
-- and a prepared copy in `.exile`):
private def g0 :=
  insertObject
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent gBase bear p1 p1)
            bear p2 p2)
          treasureCardDef p1 p0)
        equipDef p2 p2)
      shockLandDef p2 .exile)
    rggSpellDef p0 (.hand p0)

private def jailerId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p1))[0]!.id

private def stolenBearId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p2))[0]!.id

private def treasId := (g0.battlefield.filter (·.name == treasureCardDef.name))[0]!.id

private def spellId := (g0.player p0).hand.back!

private def shockExId := (g0.objects.filter (fun o => o.zone == .exile && o.name == shockLandDef.name))[0]!.id

-- Link `shockExId` to `jailerId` (`linkedExile := #[shockExId]`):
private def gLinked := g0.changeObject jailerId (.linkedExile #[shockExId])

-- Prepare `treasId` so it creates a prepared copy in `.exile`, put a `+1/+1` counter on `treasId`,
-- and attach continuous effects keyed to `treasId` plus `p1`'s Layer-2 control of `stolenBearId`:
private def gPrepared :=
  let g1 := gLinked.record (GameEvent.designation gLinked.turnNumber (gLinked.snapshot (gLinked.object! treasId)) .prepared true (cause := testCause))
  let g2 := g1.ensurePreparedCopy (g1.object! treasId)
  let g3 := g2.recordPutCounters treasId .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let g4 := g3.createEffect (.layered (.objects #[stolenBearId]) (.control p1) .indefinite) (cause := some testCause)
  let g5 := g4.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.whileSourceOnBattlefield treasId)) (cause := some testCause)
  let g6 := g5.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.untilSourceLeaves treasId)) (cause := some testCause)
  let g7 := g6.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.whileSourceHasCounter treasId .plusOnePlusOne)) (cause := some testCause)
  g7.createEffect (.gameRule (.cantUntap stolenBearId treasId) .indefinite) (cause := some testCause)

-- `p0` proposes `rggSpellDef` (entering non-replacement `.activateManaAbilities p0`),
-- sacrifices `treasId` for `{R}` (`treasId -> treasGyId`), and then `p1` concedes!
-- During `p1`'s departure:
--  * `jailerId` leaves the game and `shockLinkedId` returns to the battlefield under CR 610.3,
--    opening `.chooseReplacement p2` for `.entersUntappedPayLife 2`, where `p2` pays 2 life
--    (`depReplacementPending == true` `.costPayment .life p2`!).
private def gCast := mustApply gPrepared p0 (.cast spellId)

private def gAfterTreas := mustApply gCast p0 (.tapForMana treasId (.colored .red))

private def gConcedePaused := mustApply gAfterTreas p1 .concede

private def payLifeChoice : ReplacementId :=
  match gConcedePaused.pending with
  | .chooseReplacement _ choices =>
    choices.find? (·.kind == .entersUntappedPayLife 2) |>.get!
  | _ => default

private def gAfterConcede := mustApply gConcedePaused p2 (.chooseReplacement payLifeChoice)

-- Now `gAfterConcede.pending == .activateManaAbilities p0`; `p0` attempts `.pay` with only `{R}`,
-- reversing the proposal via `reverseToProposalCheckpointCore?`:
private def gRev := mustApply gAfterConcede p0 .pay

#guard
  let shockChoicePaused :=
    match gConcedePaused.pending with
    | .chooseReplacement chooser choices =>
      chooser == p2 && choices.any (·.kind == .entersUntappedPayLife 2)
    | _ => false
  let shockBf := (gRev.permanentsOf p2).find? (·.name == shockLandDef.name)
  mustHold "1a.nonRepDepSpanAndCleanupOk" shockChoicePaused &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (gAfterConcede.pending == .activateManaAbilities p0) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" gRev.proposalCheckpoints.isEmpty &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" gRev.proposedSpell.isNone &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (gRev.pending == .none) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p1).leftTheGame) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (-- `p2`'s shock land returned untapped and `p2`'s 2-life payment was preserved across reversal:
    shockBf.any (fun o => !o.status.tapped))

#guard
  let equipId := (g0.battlefield.filter (·.name == equipDef.name))[0]!.id
  let prepCopyId := (gPrepared.preparedCopyOf? treasId).get!.id
  -- Also verify `applyKeptEvent` remaps `.unattached` when a permanent `equipId`
  -- became unattached during a kept departure:
  let gAttach0 :=
    gPrepared.attachSourceTo (gPrepared.object! equipId) (gPrepared.object! jailerId) (cause := some testCause)
  let gAttachCast := mustApply gAttach0 p0 (.cast spellId)
  let gAttachConcedeP := mustApply gAttachCast p1 .concede
  let gAttachConcede :=
    match gAttachConcedeP.pending with
    | .chooseReplacement q cs => mustApply gAttachConcedeP q (.chooseReplacement cs[0]!)
    | _ => gAttachConcedeP
  let gAttachRev := mustApply gAttachConcede p0 .pay
  let unattachAndDesigOk :=
    (gAttachRev.object! equipId).attachedTo.isNone
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p2).life == 18) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (-- `treasId` (moved during the reversed proposal and owned by departing `p1`) and its prepared copy
    -- and `treasId`-scoped continuous effects were all cleaned up by `cleanupRemappedLeavingId`:
    (gRev.findObject? treasId).isNone) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.findObject? prepCopyId).isNone) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (!gRev.activeEffects.any (fun (_, eff) =>
      eff.duration == .whileSourceOnBattlefield treasId ||
      eff.duration == .untilSourceLeaves treasId ||
      eff.duration == .whileSourceHasCounter treasId .plusOnePlusOne ||
      (match eff with
       | .gameRule (.cantUntap _ s) _ => s == treasId
       | .permission _ (.playFromExile _ perm) _ => perm.prepareSource == some treasId
       | _ => false))) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p0).manaPool.total == 0) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p0).hand.contains spellId) &&
  mustHold "1.replay" (replayOk #[gConcedePaused]) &&
  mustHold "1.replay" (replayOk #[gAfterConcede]) &&
  mustHold "1.replay" (replayOk #[gRev]) &&
  mustHold "1b.unattachAndDesigOk" unattachAndDesigOk &&
  mustHold "1.replay" (replayOk #[gAttachConcede]) &&
  mustHold "1.replay" (replayOk #[gAttachRev])

end Part5G34

-- 2. CR 108.3 / 113.8 / 601.2 / 800.4a / 810.8a:
--    Multi-departure `concedePlayersLoop` / `leavePlayersWhoLost` `popOuter` accumulation,
--    and stack-ability `!representedByCard` non-owner survival on owner departure.
namespace Part5G35

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

-- 2a. `leavePlayersWhoLost` with two departing players (`p1` and `p2`) where `p1`'s departure
--     populates `saved?` (`po = false`) and `p2`'s departure sets `po = true` (after pushing
--     an outer continuation): `popOuter := popOuter || po` preserves `popOuter == true`!
private def gBase := mkThreePlayer27i1 2713

-- 2c. When `redirectPendingAfterLeave` preserves a surviving player's prompt in `curPending`
--     (e.g. `.payWard p0 ...`) while `wasAbortedProposal == true` and `postCastCleanup` has 2+
--     exiled cards (`.cascadeBottom`), `orderBottomInCleanup` orders the cards directly via
--     `moveIdsInOrder` instead of opening `.resolveRandom (.orderInto ...)`, preserving `.payWard`:
private def gCasc0 :=
  insertObject
    (insertObject
      (insertObject
        (insertObject (gBase.change (.pushContinuationFrame {})) bear p0 .exile)
        bear p0 .exile)
      hero p0 .stack (some p0))
    bear p1 (.hand p1)

-- 2d. When an aborted proposal (`wasAbortedProposal == true`, including from `.chooseReplacement`)
--     activates `pendingMayCastFromExile`, `.pending (.resolutionChoice ...)` is restored via
--     `savedPreLeavePending?` AFTER `runEndControlExileLoop` so control-loss exiles remain inside
--     `inDepSpan`:
private def nonLandSpellDef : CardDef := {
  name := "P27i1 Exiled Bolt"
  manaCost := ⟨#[.colored .red]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }
}

private def gMayEx0 :=
  insertObject
    (addPermanent gCasc0 bear p2 p1)
    nonLandSpellDef p0 .exile

private def p2PermId := (gMayEx0.permanentsOf p1).find? (fun o => o.name == bear.name && o.owner == p2) |>.get!.id

#guard
  let pingArtDef : CardDef := {
    name := "P27i1 Ping Relic"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      effect := { body := Instruction.gainLifeFixed 2 }
    }]
  }
  let gLost0 :=
    ((gBase.change (.pushContinuationFrame {})).record
      (GameEvent.playerLost gBase.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost gBase.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let gLostWithOuter :=
    (gLost0.change (.pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }))).change
      (.pending (.scry p0 1))
  let gAfterBothLeft := gLostWithOuter.leavePlayersWhoLost
  let multiLeavePopOuterOk :=
    (gAfterBothLeft.player p1).leftTheGame &&
    (gAfterBothLeft.player p2).leftTheGame &&
    gAfterBothLeft.pending == .scry p0 1 &&
    gAfterBothLeft.tasks == #[.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }]
  -- 2b. Stack ability (`!representedByCard o`) controlled by `p0` from a `p1`-owned permanent
  --     survives when `p1` leaves the game (both when already on `.stack` and when proposed in
  --     `g.proposedSpell` with `prop.kind == .activatedAbility`):
  let gAb0 := addPermanent (gBase.addMana p0 .colorless 2) pingArtDef p1 p0
  let relicId := (gAb0.permanentsOf p0).find? (·.name == pingArtDef.name) |>.get!.id
  let gActivated := mustApply (mustApply gAb0 p0 (.activate relicId 0)) p0 .pay
  let stackAbId := gActivated.stack.back!.objectId
  let gOwnerConceded := mustApply gActivated p1 .concede
  let gAbResolved := mustApply (mustApply gOwnerConceded p0 .pass) p2 .pass
  -- Also test `isProposalAbortedByLeave` when `p0` is proposing the activation of `p1`-owned `relicId2`:
  let gAb2 := addPermanent gBase pingArtDef p1 p0
  let relicId2 := (gAb2.permanentsOf p0).find? (·.name == pingArtDef.name) |>.get!.id
  let gPropAb := mustApply gAb2 p0 (.activate relicId2 0)
  let gPropAfterP2Leaves := mustApply gPropAb p2 .concede
  let gPropAfterP1Leaves := mustApply gPropAb p1 .concede
  let gPropAfterP0Leaves := mustApply gPropAb p0 .concede
  let abNotAbortedByOwnerLeave :=
    gPropAb.proposedSpell.isSome &&
    gPropAfterP2Leaves.proposedSpell.isSome &&
    gPropAfterP1Leaves.proposedSpell.isNone &&
    gPropAfterP0Leaves.proposedSpell.isNone
  let stackAbSurvivesOk :=
    (gActivated.object! stackAbId).owner == p1 &&
    (gActivated.object! stackAbId).controller == some p0 &&
    (gActivated.object! stackAbId).abilityEffect.isSome &&
    gOwnerConceded.stack.any (·.objectId == stackAbId) &&
    (gAbResolved.player p0).life == 22 &&
    abNotAbortedByOwnerLeave
  mustHold "2a.multiLeavePopOuterOk" multiLeavePopOuterOk &&
  mustHold "2.replay" (replayOk #[gAfterBothLeft]) &&
  mustHold "2b.stackAbSurvivesOk" stackAbSurvivesOk &&
  mustHold "2.replay" (replayOk #[gActivated]) &&
  mustHold "2.replay" (replayOk #[gOwnerConceded]) &&
  mustHold "2.replay" (replayOk #[gAbResolved]) &&
  mustHold "2.replay" (replayOk #[gPropAb]) &&
  mustHold "2.replay" (replayOk #[gPropAfterP1Leaves]) &&
  mustHold "2.replay" (replayOk #[gPropAfterP0Leaves])

#guard
  let cascExIds := (gCasc0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let cCard0 := cascExIds[0]!
  let cCard1 := cascExIds[1]!
  let wardSpellId := (gCasc0.objects.filter (fun o => o.zone == .stack && o.owner == p0))[0]!.id
  let p1HandSpellId := (gCasc0.player p1).hand.back!
  let propP1 : ProposedSpell := {
    caster := p1
    cost := default
    spellId := p1HandSpellId
    original := gCasc0.object! p1HandSpellId
  }
  let gCascWard :=
    ((gCasc0.putStackEntry p0 wardSpellId).changes #[
      .pending (.payWard p0 wardSpellId default),
      .proposedSpell (some propP1),
      .postCastCleanup (some (.cascadeBottom p0 cCard0 #[cCard1]))
    ])
  let gAfterCascLeave := gCascWard.playerLeavesGame p1
  let keepArmAndBottomOrderPreservedOk :=
    gAfterCascLeave.pending == .payWard p0 wardSpellId default &&
    gAfterCascLeave.postCastCleanup.isNone &&
    (gAfterCascLeave.followMovedToZone? cCard0 (· == .library p0)).isSome &&
    (gAfterCascLeave.followMovedToZone? cCard1 (· == .library p0)).isSome
  let exBoltId := (gMayEx0.objects.filter (fun o => o.zone == .exile && o.name == nonLandSpellDef.name))[0]!.id
  let gMayEx1 :=
    gMayEx0.changes #[
      .pending (.chooseReplacement p1 #[]),
      .proposedSpell (some propP1),
      .pendingMayCastFromExile (some (p0, #[exBoltId], 1))
    ]
  let gAfterMayExLeave := gMayEx1.playerLeavesGame p1
  let expectedFra := Pending.resolutionChoice p0 (.castDuringResolution (.exileCasts #[exBoltId] 1))
  let exileIdx? := gAfterMayExLeave.events.findIdx? (fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ _ => true
    | _ => false)
  let fraPendingIdx? := gAfterMayExLeave.events.findIdx? (fun ev =>
    ev == .engine gAfterMayExLeave.turnNumber (.pending expectedFra) none)
  let mayCastFromExileDepSpanOk :=
    gAfterMayExLeave.pending == expectedFra &&
    gAfterMayExLeave.pendingMayCastFromExile.isNone &&
    (gAfterMayExLeave.followMovedToZone? p2PermId (· == .exile)).isSome &&
    match exileIdx?, fraPendingIdx? with
    | some eIdx, some pIdx => eIdx < pIdx
    | _, _ => false
  mustHold "2c.keepArmAndBottomOrderPreservedOk" keepArmAndBottomOrderPreservedOk &&
  mustHold "2.replay" (replayOk #[gAfterCascLeave]) &&
  mustHold "2d.mayCastFromExileDepSpanOk" mayCastFromExileDepSpanOk &&
  mustHold "2.replay" (replayOk #[gAfterMayExLeave])

#guard
  -- 2e. When `redirectPendingAfterLeave` hands off a prompt to the next player
  --     (e.g. `.discardChain #[p2]` on `p1` -> `.discardChain #[]` on `p2`), it returns the
  --     next `Pending` without journaling `.pending` inside `playerLeavesGameCore`'s batch, so
  --     control-loss exiles still precede `restoreSavedPostLeave`'s `.pending` event:
  let gDiscHandoffBase := insertObject gMayEx0 bear p2 (.hand p2)
  let mkDiscSpec (who : PlayerId) (rest : Array PlayerId) : ObjectChoiceSpec := {
    candidates := gDiscHandoffBase.discardableHandIds who
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain rest
    acceptDiscardAlias := true
  }
  let gDiscHandoff0 :=
    gDiscHandoffBase.change (.pending (.resolutionChoice p1 (.chooseObjects (mkDiscSpec p1 #[p2]))))
  let gAfterDiscHandoffLeave := gDiscHandoff0.playerLeavesGame p1
  let expectedDisc := Pending.resolutionChoice p2 (.chooseObjects (mkDiscSpec p2 #[]))
  let discExileIdx? := gAfterDiscHandoffLeave.events.findIdx? (fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ _ => true
    | _ => false)
  let discPendingIdx? := gAfterDiscHandoffLeave.events.findIdx? (fun ev =>
    ev == .engine gAfterDiscHandoffLeave.turnNumber (.pending expectedDisc) none)
  let discardHandoffDepSpanOk :=
    gAfterDiscHandoffLeave.pending == expectedDisc &&
    (gAfterDiscHandoffLeave.followMovedToZone? p2PermId (· == .exile)).isSome &&
    match discExileIdx?, discPendingIdx? with
    | some eIdx, some pIdx => eIdx < pIdx
    | _, _ => false
  mustHold "2e.discardHandoffDepSpanOk" discardHandoffDepSpanOk &&
  mustHold "2.replay" (replayOk #[gAfterDiscHandoffLeave])

end Part5G35

-- 3. CR 608.2g / 701.22 / 701.23 / 701.25 / 800.4a,c–d:
--    `beginLibrarySearch` / `beginScry` / `beginSurveil` & `!g.stillInGame` guards on a player
--    with `leftTheGame == true` (even if `lost == false`), plus `ResolutionChoices.answerResolutionChoice`
--    stashing `pendingReplacement` onto `outerPendingReplacements` across accept-cast branches.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := mkThreePlayer27i1 2714
  -- Record `.leftGame p1` directly so `(g.player p1).leftTheGame == true` while `lost == false`:
  let gLeftOnly :=
    gBase.record (GameEvent.playerLeftGame gBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let stillInGameCheck :=
    !gLeftOnly.stillInGame p1 &&
    !gLeftOnly.livingPlayers.any (·.id == p1)
  -- `beginLibrarySearch`, `beginScry`, `beginSurveil`, `offerMaySearchBasics`, `createToken`,
  -- `createOneToken`, `makeFrc` (`.gingerbrute` when monarch), and `resolveDelayedTrigger`
  -- (`.endStepReturn` / `.endStepGraveReturn`) all no-op for `p1`:
  let sIdx := gLeftOnly.events.size
  let gSearch := gLeftOnly.beginLibrarySearch p1 isBasicLandCard "a basic land card" .hand 1
  let gScry := gLeftOnly.beginScry p1 2
  let gSurveil := gLeftOnly.beginSurveil p1 2
  let gOffer := gLeftOnly.offerMaySearchBasics p1 1
  let (gTokObjs, tokObj) := gLeftOnly.createToken p1 bear (count := 2)
  let (gOneTok, oneTokObj) := gLeftOnly.createOneToken p1 bear
  let gMonarchLeft :=
    (gBase.becomeMonarch p1).record
      (GameEvent.playerLeftGame gBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let gMakeFrc :=
    gMonarchLeft.applyAbilityEffect p1
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none
  let gExBear := insertObject gLeftOnly bear p1 .exile
  let exBearId := gExBear.objects.back!.id
  let gGyBear := insertObject gExBear bear p1 (.graveyard p1)
  let gyBearId := (gGyBear.player p1).graveyard.back!
  let gEndRet := gGyBear.resolveDelayedTrigger p1 (.endStepReturn exBearId) testCause none none #[]
  let gEndGyRet := gEndRet.resolveDelayedTrigger p1 (.endStepGraveReturn gyBearId p1) testCause none none #[]
  let guardsOk :=
    stillInGameCheck &&
    gSearch.events.size == sIdx && gSearch.pending == .none &&
    gScry.log == gLeftOnly.log && gScry.continuations.isEmpty && gScry.pending == .none &&
    gSurveil.log == gLeftOnly.log && gSurveil.continuations.isEmpty && gSurveil.pending == .none &&
    gOffer.events.size == sIdx && gOffer.pending == .none &&
    tokObj.id == noSourceSentinelId && gTokObjs.battlefield.size == gLeftOnly.battlefield.size &&
    oneTokObj.id == noSourceSentinelId && gOneTok.battlefield.size == gLeftOnly.battlefield.size &&
    gMakeFrc.battlefield.size == gMonarchLeft.battlefield.size &&
    (gEndGyRet.object! exBearId).zone == .exile &&
    (gEndGyRet.object! gyBearId).zone == .graveyard p1

  -- `ResolutionChoices.answerResolutionChoice` preserves outer tasks under the proposal scope
  -- across all `castDuringResolution` cleanup/filter modes:
  let rSpellDef : CardDef := {
    name := "P27i1 Red Inst"
    manaCost := ⟨#[.colored .red]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let stashedTask : TaskFrame := .interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }
  let gStash0 :=
    ((insertObject (insertObject (insertObject (addPermanent gBase bear p0 p0) rSpellDef p0 .exile) rSpellDef p0 (.hand p0))
      rSpellDef p0 (.graveyard p0)).change (.pushContinuationFrame {})).change
      (.pushTask stashedTask)
  let exId := (gStash0.objects.filter (fun o => o.zone == .exile && o.name == rSpellDef.name))[0]!.id
  let handId := (gStash0.player p0).hand.back!
  let gyId := (gStash0.player p0).graveyard.back!
  let checkStashed (fc : ResolutionChoice) (act : Action) : Bool :=
    let gAsk := gStash0.change (.pending (.resolutionChoice p0 fc))
    let gAcc := mustApply gAsk p0 act
    gAcc.tasks[0]? == some stashedTask &&
      gAcc.tasks.back?.any TaskFrame.isProposalScope &&
      Game.replayEvents gAcc.events == gAcc
  let stashOk :=
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .bottomExiledRandom p0 #[exId] }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .bottomExiledRandom p1 #[] }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .ceaseCopy }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[handId], withoutPaying := true,
      filter := .fromHandInstantOrSorcery p0 }) (.choosePermanents #[handId]) &&
    checkStashed (.castDuringResolution (.exileCasts #[exId] 1)) (.choosePermanents #[exId]) &&
    checkStashed (.castDuringResolution {
      eligible := #[gyId], withoutPaying := false, exileInstantSorceryInstead := true,
      filter := .fromGraveyardArtifactInstantOrSorcery }) (.choosePermanents #[gyId])

  mustHold "3a.guardsOk" guardsOk &&
  mustHold "3b.stashOk" stashOk &&
  mustHold "3.replay" (replayOk #[gLeftOnly, gEndGyRet])

end Phase27Item1EventAlignment

/-! ### Phase 27 Item 2: Slot-0 optional target entry, final-optional-slot `Action.decline`
(`GameEvent.targeted` & `prevDone`), modal triggered-ability optional modes & Layer-3 /
`eachOpponent` / `dividedDamage` helpers, CR 115.7d relational-group retargeting exemptions,
`canPayAnnouncedAdditional` `flashback` forwarding, and `enterProposalWindow` non-mana activation -/
section Phase27Item2EventAlignment

-- 1. CR 115.1c–d / 601.2c / 603.2 / 700.2d / 702.21a:
--    Slot-0 optional entry in `beginResolutionCastTargets` & `afterAdditionalCostAnnounced`,
--    and `Action.decline` on final optional slot(s) recording `GameEvent.targeted` (`targetsAnnounced`)
--    and firing deferred `.ward` / `.becomesTarget` / `.youTargetSomething` triggers (`prevDone == false`).
namespace Part5G37

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def optArtMode : Effect := {
  targets := TargetSpec.artifact.asUpTo 1
  body := Instruction.destroy (.target 0)
}

private def reqCreatureMode : Effect := {
  targets := .creature
  body := Instruction.putPlusOne (.target 0) 1
}

private def twoModeSpellDef : CardDef := {
  name := "P27i2 Two Mode Spell"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  keywords := #[.teamwork 2]
  spellAbility := some { effect := {
    body := .chooseModes {
      altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
      modes := #[optArtMode, reqCreatureMode]
    }
  } }
}

private def wardBearDef : CardDef := {
  bear with
  name := "P27i2 Ward Bear"
  keywords := #[.ward (CostSpec.ofGeneric 1)]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .thisBecomesTargetByOpponent { body := Instruction.gainLifeFixed 1 }]
}

private def youTargetWatcherDef : CardDef := {
  name := "P27i2 Target Watcher"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.watchYouTargetDrawOnce]
}

private def g0 :=
  insertObject
    (addPermanent
      (addPermanent (emptyHand miniAfterDraw p0) wardBearDef p1 p1)
      youTargetWatcherDef p0 p0)
    twoModeSpellDef p0 (.hand p0)

private def wardBearId := (g0.permanentsOf p1).find? (·.name == wardBearDef.name) |>.get!.id

-- 1a. `afterAdditionalCostAnnounced` (`teamwork` choose-both with 0 artifacts on battlefield):
--     slot 0 (`optArtMode`) is optional with 0 legal targets while slot 1 (`reqCreatureMode`) has
--     `wardBearId`, so entering with both modes enters `.chooseTargets p0` instead of reversing!
private def gWithHelper := addPermanent g0 bear p0 p0

private def helperId := (gWithHelper.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  let spellId := (g0.player p0).hand.back!
  let gCastBoth := mustApply (mustApply (mustApply gWithHelper p0 (.cast spellId)) p0 (.chooseMode 0)) p0 (.announceTeamwork true)
  let gAfterTeamwork := mustApply gCastBoth p0 (.choosePermanents #[helperId])
  -- Slot 0 has 0 legal targets (no artifacts on battlefield), yet `gAfterTeamwork.pending == .chooseTargets p0`;
  -- `p0` declines optional slot 0, then targets `wardBearId` for mandatory slot 1!
  let gDeclSlot0 := mustApply gAfterTeamwork p0 .decline
  let gDoneBoth := mustApply gDeclSlot0 p0 (.target (.permanent wardBearId))
  let slot0EntryOk :=
    gAfterTeamwork.pending == .chooseTargets p0 &&
    gDeclSlot0.pending == .chooseTargets p0 &&
    gDoneBoth.stack.size >= 1
  mustHold "1a.slot0EntryOk" slot0EntryOk &&
  mustHold "1.replay" (replayOk #[gDoneBoth])

#guard
  -- 1b. Declining the FINAL optional slot records `GameEvent.targeted` with `targetsAnnounced == true`
  --     and fires `.ward`, `.becomesTarget`, and `.youTargetSomething` for the target chosen in slot 0!
  let reqFirstOptSecondDef : CardDef := {
    name := "P27i2 Req Then Opt"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    keywords := #[.teamwork 2]
    spellAbility := some { effect := {
      body := .chooseModes {
        altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
        modes := #[reqCreatureMode, optArtMode]
      }
    } }
  }
  let g1 := insertObject gWithHelper reqFirstOptSecondDef p0 (.hand p0)
  let reqOptId := (g1.player p0).hand.back!
  let gCastRO := mustApply (mustApply (mustApply g1 p0 (.cast reqOptId)) p0 (.chooseMode 0)) p0 (.announceTeamwork true)
  let gAfterTeamRO := mustApply gCastRO p0 (.choosePermanents #[helperId])
  -- Slot 0: choose `wardBearId` (mandatory); Slot 1 (`optArtMode`) is still unchosen, so triggers wait:
  let gSlot0Chosen := mustApply gAfterTeamRO p0 (.target (.permanent wardBearId))
  let sBeforeDecl := gSlot0Chosen.events.size
  -- Slot 1: decline the final optional slot!
  let gFinalDecl := mustApply gSlot0Chosen p0 .decline
  let targetedRecorded :=
    (gFinalDecl.events.extract sBeforeDecl gFinalDecl.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.targeted _ tgts _ skipped)) =>
        tgts == #[Target.permanent wardBearId] && skipped == #[1]
      | _ => false
  -- Both `.ward`, `.becomesTarget`, and `.youTargetSomething` fired (putting triggers on stack / waiting):
  let finalDeclTriggersOk :=
    targetedRecorded &&
    (gFinalDecl.stack.size + gFinalDecl.waitingTriggers.size >= 3)
  -- Also verify `beginResolutionCastTargets` allows entering `.chooseTargets` when slot 0 is optional
  -- and has 0 legal targets:
  let gExTwo := (insertObject gWithHelper { twoModeSpellDef with keywords := #[], spellAbility := some { effect := { body := .chooseModes { modes := #[optArtMode, reqCreatureMode] } } }} p0 .exile).change (.pushContinuationFrame {})
  let exTwoId := gExTwo.objects.back!.id
  let gAskCasc := gExTwo.change (.pending (.resolutionChoice p0 (.castDuringResolution {
    eligible := #[exTwoId], withoutPaying := true, acceptSingle := true,
    cleanup := .bottomExiledRandom p0 #[] })))
  let gResCast := mustApply (mustApply gAskCasc p0 .accept) p0 (.chooseMode 0)
  let gResDecl := mustApply gResCast p0 .decline
  let resCastZeroOk :=
    gResCast.pending == .chooseTargets p0 &&
    gResDecl.stack.size == 1 &&
    gResDecl.stack[0]!.targetsAnnounced
  mustHold "1b.finalDeclTriggersOk" finalDeclTriggersOk &&
  mustHold "1.replay" (replayOk #[gFinalDecl]) &&
  mustHold "1c.resCastZeroOk" resCastZeroOk &&
  mustHold "1.replay" (replayOk #[gResDecl])

end Part5G37

-- 2. CR 115.1c–d / 115.7d / 118.9a / 602.2b / 603.3c–d / 612 / 700.2 / 702.34a:
--    Modal triggered-ability optional mode `decline` & `Agent`, 2-player `eachOpponent` trigger
--    termination, `triggerModesOf` Layer-3 & `triggerModeChoosable` `eachOpponent` / `dividedDamage`,
--    CR 115.7d relational-group retargeting exemptions, `canPayAnnouncedAdditional` `flashback`
--    forwarding, and `enterProposalWindow` non-mana ability activation.
namespace Part5G38

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def artDef : CardDef := { name := "P27i2 Opp Artifact", types := #[.artifact] }

#guard
  -- 2a. 2-player non-modal `eachOpponent` optional trigger (`1` slot in `spec.slots`) terminates cleanly
  --     when `p0` declines slot 0 (marking `targetsAnnounced == true` instead of re-prompting!),
  --     and modal triggered ability with a single optional-target mode (`obj.triggeredAbility.isSome &&
  --     obj.abilityEffect.any (·.allowsZeroTargets)`) allows `.decline` and `Agent.choose`:
  let eachOppOptAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters {
    targets := (.forEachOpponentControlled (.hasType .artifact) (.upTo 1))
    body := Instruction.gainLifeFixed 1
  }
  let eachOppPermDef : CardDef := {
    bear with
    name := "P27i2 EachOpp Trigger"
    triggeredAbilities := #[eachOppOptAb]
  }
  let gEo0 := addPermanent miniAfterDraw artDef p1 p1
  let gEo1 := insertObject gEo0 eachOppPermDef p0 (.hand p0)
  let eoHandId := (gEo1.player p0).hand.back!
  let (gEoPut, eoPermId) := gEo1.putOntoBattlefield eoHandId p0 (cause := some testCause)
  let gEoTrig := (gEoPut.afterPermanentEnters (gEoPut.object! eoPermId)).receivePriority p0
  let gEoDecl := mustApply gEoTrig p0 .decline
  let eachOppDeclineTerminatesOk :=
    gEoTrig.pending == .chooseTargets p0 &&
    gEoDecl.pending == .none &&
    gEoDecl.stack.size == 1 &&
    gEoDecl.stack[0]!.targetsAnnounced &&
    gEoDecl.stack[0]!.targets.isEmpty
  -- Modal triggered ability with `modes` where mode 0 has `allowsZeroTargets == true`:
  let modalOptMode0 : Effect := {
    targets := (.ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])) (.upTo 1))
    body := Instruction.putPlusOne (.target 0) 1
  }
  let modalUntargetedMode1 : Effect := {
    body := Instruction.gainLifeFixed 2
  }
  let modalTrigPermDef : CardDef := {
    bear with
    name := "P27i2 Modal Trigger"
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisEnters #[modalOptMode0, modalUntargetedMode1]
    ]
  }
  let gMt0 := insertObject miniAfterDraw modalTrigPermDef p0 (.hand p0)
  let mtHandId := (gMt0.player p0).hand.back!
  -- Layer-3 text change active as `mtPermId` enters (`Elf` -> `Bear`) is applied ONCE when
  -- `triggeredAbilities` extracts the ETB trigger, seen by `g.triggerModesOf` AND reflected
  -- in canonical `ToOracle` rendering (Phase 3 retires stale `noun : String`):
  let gMtL3 :=
    gMt0.createEffect
      (.layered (.creaturesControlledBy p0) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let (gMtPut, mtPermId) := gMtL3.putOntoBattlefield mtHandId p0 (cause := some testCause)
  let gMtTrig := gMtPut.receivePriority p0
  let trigStackObj := gMtTrig.object! gMtTrig.stack[0]!.objectId
  let modesL3 := gMtTrig.triggerModesOf trigStackObj
  let triggerModesL3Ok :=
    modesL3[0]!.targetSpec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .bear), .hasType .creature])) (.upTo 1) &&
    modesL3[0]!.targetSpec.noun == "up to one target Bear creature"
  -- Choose mode 1 (untargeted): `.triggerModes` marks `targetsAnnounced == true` immediately!
  let gMtMode1 := mustApply gMtTrig p0 (.chooseMode 1)
  let untargetedModeMarksAnnouncedOk :=
    gMtMode1.pending == .none && gMtMode1.stack[0]!.targetsAnnounced
  -- Choose mode 0 (`allowsZeroTargets := true`) when no other Bear is targeted -> `Agent.choose`
  -- or `Action.decline` declines cleanly!
  let gMtNoBearTrig := (gMtTrig.move mtPermId .exile none (cause := some testCause)).1
  let gMtMode0 := mustApply gMtNoBearTrig p0 (.chooseMode 0)
  let agentDeclinesModalOpt :=
    gMtMode0.pending == .chooseTargets p0 &&
    (match Agent.choose gMtMode0 p0 with | some .decline => true | _ => false)
  let gMtMode0Decl := mustApply gMtMode0 p0 .decline
  let modalOptDeclineOk :=
    agentDeclinesModalOpt &&
    gMtMode0Decl.pending == .none &&
    gMtMode0Decl.stack[0]!.targetsAnnounced
  mustHold "2a.eachOppDeclineTerminatesOk" eachOppDeclineTerminatesOk &&
  mustHold "2.replay" (replayOk #[gEoDecl]) &&
  mustHold "2a.triggerModesL3AndModalOptOk" triggerModesL3Ok &&
  mustHold "2a.triggerModesL3AndModalOptOk" untargetedModeMarksAnnouncedOk &&
  mustHold "2.replay" (replayOk #[gMtMode1]) &&
  mustHold "2a.triggerModesL3AndModalOptOk" modalOptDeclineOk &&
  mustHold "2.replay" (replayOk #[gMtMode0Decl])

#guard
  -- 2b. CR 115.7d relational-group retargeting exemption in `validTargetArrayForEntry`:
  --     if group 0 (`#[0, 1]` in `constraintPosGroups`) no longer shares a card type on the board,
  --     keeping slots 0 and 1 unchanged while changing slot 2 (`#[2]`) is STILL legal under
  --     `allowUnchangedIllegal := true`!
  let relSpec : TargetSpec := TargetSpec.twoNonlandsSharingType.append .creature
  let gRel0 := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear p0 p0) artDef p0 p0) bear p1 p1) bear p1 p1
  let c0 := (gRel0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let a0 := (gRel0.permanentsOf p0).find? (·.name == artDef.name) |>.get!.id
  let p1Bears := (gRel0.permanentsOf p1).filter (·.name == bear.name)
  let c1 := p1Bears[0]!.id
  let c2 := p1Bears[1]!.id
  let relEntry : StackEntry := {
    objectId := c0
    controller := p0
    targets := #[.permanent c0, .permanent a0, .permanent c1]
    targetsAnnounced := true
  }
  let candidateChangedSlot2 : Array Target := #[.permanent c0, .permanent a0, .permanent c2]
  -- `c0` (creature) and `a0` (artifact) do not currently share a card type, yet slots 0 and 1
  -- are unchanged while slot 2 changes from `c1` to `c2`:
  let relRetargetOk :=
    !gRel0.validTargetArrayForEntry relEntry (gRel0.object! c0) relSpec candidateChangedSlot2 (allowUnchangedIllegal := false) &&
    gRel0.validTargetArrayForEntry relEntry (gRel0.object! c0) relSpec candidateChangedSlot2 (allowUnchangedIllegal := true)
  -- 2c. `canPayAnnouncedAdditional` `flashback := some false` forwarding and
  --     `enterProposalWindow` non-mana activated ability skipping `.activateManaAbilities`:
  let beholdFlashCard : CardDef := {
    name := "P27i2 Behold Flashback"
    manaCost := ManaCost.ofGeneric 5
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .dragon 2)] }
    keywords := #[.flashback CostSpec.empty]
  }
  let gBf0 := insertObject (emptyHand miniAfterDraw p0) beholdFlashCard p0 (.graveyard p0)
  let bfGyId := (gBf0.player p0).graveyard.back!
  -- With 0 mana and no Dragon to behold, `flashback := none` would inspect `flashback := some 0`
  -- in graveyard, whereas `flashback := some false` (`withoutPaying := false` on `.mayCastCards`)
  -- sees `{5} + {2}` and returns `false`, so `defaultChoiceAction` declines!
  let canPayFlashbackFalseOk :=
    !gBf0.canPayAnnouncedAdditional p0 (gBf0.object! bfGyId) (gBf0.availableMana p0) (flashback := some false) &&
    (match gBf0.defaultChoiceAction p0 (.castDuringResolution {
        eligible := #[bfGyId], withoutPaying := false, defaultTryCast := true, agentTryCast := true
      }) with | .decline => true | _ => false)
  -- `enterProposalWindow` for a non-mana activated ability (`tap := true, mana := empty`) after
  -- choosing a mode skips `.activateManaAbilities` and activates directly onto `.stack`:
  let modalTapArtDef : CardDef := {
    name := "P27i2 Modal Tap Relic"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[
      { body := Instruction.gainLifeFixed 1 },
      { body := Instruction.gainLifeFixed 2 }
    ]]
  }
  let gTap0 := addPermanent miniAfterDraw modalTapArtDef p0 p0
  let tapRelicId := (gTap0.permanentsOf p0).find? (·.name == modalTapArtDef.name) |>.get!.id
  let gTapAct := mustApply gTap0 p0 (.activate tapRelicId 0)
  let gTapMode := mustApply gTapAct p0 (.chooseMode 1)
  let nonManaProposalWindowOk :=
    gTapMode.pending == .none &&
    gTapMode.proposedSpell.isNone &&
    gTapMode.stack.size == 1 &&
    (gTapMode.object! tapRelicId).status.tapped
  mustHold "2b.relRetargetOk" relRetargetOk &&
  mustHold "2c.canPayFlashbackAndNonManaWindowOk" canPayFlashbackFalseOk &&
  mustHold "2c.canPayFlashbackAndNonManaWindowOk" nonManaProposalWindowOk &&
  mustHold "2.replay" (replayOk #[gTapMode])

end Part5G38

end Phase27Item2EventAlignment

/-! ### Phase 27 Item 3: CR 616.1 `affectedPlayer` stamping across 5 replacement gatherers,
pause-safe `makeFrc` / `exileTopPlayIfYouControlSubtype` / `.untapPermanent`,
LKI damage-source / power / counter / MV fallbacks, and Saga `applyChapterEffect` `sourceId` -/
section Phase27Item3EventAlignment

-- 1. CR 616.1 / 616.1g:
--    `affectedPlayer` stamping across `replaceCountersPutChoice`, `gainLife`,
--    `drawOneWithReplacements`, `applyConnive`, and `replaceTokenBatchesChoice`
--    routes competing replacement choices to the affected player `p1` (even when `spec.affectedPlayer`
--    was initialized to `p0` at effect creation).
namespace Part5G39

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent miniAfterDraw bear p1 p1

private def p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

#guard
  -- 1a. `replaceCountersPutChoice` on `p1`'s permanent prompts `p1`:
  let cntAdd : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some p1BearId, counterKind := some .plusOnePlusOne }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1
  }
  let cntMul : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .plusOnePlusOne }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2
  }
  let gCnt :=
    ((gBase.createEffect (.replacement cntAdd) (cause := some testCause)).createEffect
      (.replacement cntMul) (cause := some testCause)).addCounters
      (gBase.object! p1BearId) .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let cntChooserOk :=
    match gCnt.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1b. `gainLife` for `p1` prompts `p1`:
  let lifeAdd : ReplacementSpec := {
    id := { kind := .addLifeGain, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyLifeGain p1 1 1
  }
  let lifeMul : ReplacementSpec := {
    id := { kind := .multiplyLifeGain, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyLifeGain p1 0 2
  }
  let gLife :=
    ((gBase.createEffect (.replacement lifeAdd) (cause := some testCause)).createEffect
      (.replacement lifeMul) (cause := some testCause)).gainLife p1 2
  let lifeChooserOk :=
    match gLife.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1c. `drawOneWithReplacements` for `p1` prompts `p1`:
  let drawR1 : ReplacementSpec := {
    id := { kind := .drawTwoExceptFirstDrawStep, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .replaceDraw p1 2 false
  }
  let drawR2 : ReplacementSpec := {
    id := { kind := .drawTwoExceptFirstDrawStep, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .replaceDraw p1 3 false
  }
  let gDraw :=
    ((gBase.createEffect (.replacement drawR1) (cause := some testCause)).createEffect
      (.replacement drawR2) (cause := some testCause)).draw p1 1
  let drawChooserOk :=
    match gDraw.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  mustHold "1.affectedPlayerStampingOk" cntChooserOk &&
  mustHold "1.replay" (replayOk #[gCnt]) &&
  mustHold "1.affectedPlayerStampingOk" lifeChooserOk &&
  mustHold "1.replay" (replayOk #[gLife]) &&
  mustHold "1.affectedPlayerStampingOk" drawChooserOk &&
  mustHold "1.replay" (replayOk #[gDraw])

#guard
  -- 1d. `applyConnive` on `p1`'s creature prompts `p1`:
  let conAdd : ReplacementSpec := {
    id := { kind := .asEntersChooseCardNamePrompt, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .extraDrawOnConnive p1 1
  }
  let conMul : ReplacementSpec := {
    id := { kind := .extraDrawOnConnive, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .extraDrawOnConnive p1 2
  }
  let gCon :=
    ((gBase.createEffect (.replacement conAdd) (cause := some testCause)).createEffect
      (.replacement conMul) (cause := some testCause)).applyConnive p1 (some p1BearId)
  let conniveChooserOk :=
    match gCon.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1e. `replaceTokenBatchesChoice` for `p1` prompts `p1`:
  let tokAdd : ReplacementSpec := {
    id := { kind := .foodAlsoCreatesTreasure, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .createExtraTokenWithFood p1 Game.treasureToken
  }
  let tokMul : ReplacementSpec := {
    id := { kind := .artifactTokensBecomeDragons, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .artifactTokensBecome p1 Game.dragon55flyingToken
  }
  let (gTok, _) :=
    ((gBase.createEffect (.replacement tokAdd) (cause := some testCause)).createEffect
      (.replacement tokMul) (cause := some testCause)).createToken p1 Game.foodToken (cause := some testCause)
  let tokChooserOk :=
    match gTok.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  mustHold "1.affectedPlayerStampingOk" conniveChooserOk &&
  mustHold "1.replay" (replayOk #[gCon]) &&
  mustHold "1.affectedPlayerStampingOk" tokChooserOk &&
  mustHold "1.replay" (replayOk #[gTok])

end Part5G39

-- 2. Pause-safe `makeFrc`, `exileTopPlayIfYouControlSubtypeLoop`, `.untapPermanent` resume checks,
--    LKI damage-source / power / counter / MV fallbacks, and Saga `applyChapterEffect` `sourceId`.
namespace Part5G40

private def p0 : PlayerId := ⟨0⟩

private def gBase := addPermanent miniAfterDraw bear p0 p0

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

-- 2d. LKI fallbacks when source leaves before resolution:
--     * `applyUnifiedAbility` `.addAnyColorEqualToSourcePower` uses `lastKnownPower` (`4` green mana),
--     * `applyCreateTokens` `.alien` reads departed source's `.invasion` counters via `lastKnownCounterStatus?`,
--     * `applyTriggeredAbility` `.cascade` reads departed spell's `manaValue` via `lastKnownBefore?`,
--     * Saga chapter resolution via `Interpreter` forwards `(sourceId := sourceId)` so a
--       lifelink Saga whose chapter deals damage via `Effect` credits lifelink to the Saga's controller!
private def _h22 :=
  (gBase.recordPutCounters p0BearId .invasion 3 (byPlayer := some p0) (cause := some testCause)).move
    p0BearId (.graveyard p0) none (cause := some testCause)
private def gDepartedBear := _h22.1

#guard
  -- 2a. `makeFrc` called while `g.pending` is already `.chooseReplacement` preserves `g.recentTokenIds`:
  let rA : ReplacementId := { kind := .tokenDoubling, object := some p0BearId }
  let rB : ReplacementId := { kind := .tokenDoubling, object := none }
  let gPausedFrc :=
    (((gBase.becomeMonarch p0).change (.pushContinuationFrame {})).change
      (.recentTokenIds #[p0BearId])).change
      (.pending (.chooseReplacement p0 #[rA, rB]))
  let gAfterMakeFrc :=
    gPausedFrc.applyAbilityEffect p0
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none
  let makeFrcPreservesRecentOk :=
    gAfterMakeFrc.recentTokenIds == #[p0BearId] &&
    !gAfterMakeFrc.tasks.isEmpty
  let cntAdd0 : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some p0BearId, counterKind := some .plusOnePlusOne }
    source := some p0BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1
  }
  let cntMul0 : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .plusOnePlusOne }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2
  }
  let gExSub0 :=
    (gBase.createEffect (.replacement cntAdd0) (cause := some testCause)).createEffect
      (.replacement cntMul0) (cause := some testCause)
  let seqPauseThenExile : Effect := {
    targets := .creature
    body := .seq #[
      Instruction.putPlusOne (.target 0) 1,
      (Effect.exileTopPlayIfYouControlSubtype 2 "Elf").body
    ]
  }
  let gExSubPaused := gExSub0.applyEffect p0 seqPauseThenExile #[.permanent p0BearId]
  let gExSubDone :=
    match gExSubPaused.pending with
    | .chooseReplacement q cs => mustApply gExSubPaused q (.chooseReplacement cs[0]!)
    | _ => gExSubPaused
  let exPerms := gExSubDone.activeEffects.filter fun (_, eff) =>
    match eff with
    | .permission (some q) (.playFromExile exId perm) _ =>
      q == p0 && perm.whileExiled && perm.requireSubtype == some .elf &&
        (gExSubDone.findObject? exId).any (fun o => o.zone == .exile && o.status.faceDown)
    | _ => false
  let exileTopLoopOk :=
    (match gExSubPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gExSubDone.pending == .none &&
    exPerms.size == 2
  -- 2c. `stepWorkStep` `.untapPermanent` respects `hostCantBecomeUntapped`:
  let gTappedBear :=
    (gBase.becomeTapped (gBase.object! p0BearId)).createEffect
      (.gameRule (.cantUntap p0BearId p0BearId) (.whileSourceOnBattlefield p0BearId)) (cause := some testCause)
  let gResumeUntap := gTappedBear.stepWorkStep (.untapPermanent p0BearId false true none)
  let untapGuardOk :=
    (gResumeUntap.object! p0BearId).status.tapped &&
    gResumeUntap.log.any (·.contains "can't become untapped")
  let gManaLki :=
    mustApply
      (gDepartedBear.applyUnifiedAbility p0
        Effect.addAnyColorEqualToSourcePower #[] (some p0BearId) (some 4) none)
      p0 (.chooseMode 4)
  let gAlienLki :=
    gDepartedBear.applyTriggeredAbility p0 .onCombatCreateAlienPerInvasion (some p0BearId)
  mustHold "2a.makeFrcPreservesRecentOk" makeFrcPreservesRecentOk &&
  mustHold "2b.exileTopLoopOk" exileTopLoopOk &&
  mustHold "2.replay" (replayOk #[gExSubPaused]) &&
  mustHold "2.replay" (replayOk #[gExSubDone]) &&
  mustHold "2c.untapGuardOk" untapGuardOk &&
  mustHold "2.replay" (replayOk #[gResumeUntap]) &&
  mustHold "2d.manaLkiOk" ((gManaLki.player p0).manaPool.green == 4) &&
  mustHold "2.replay" (replayOk #[gManaLki]) &&
  mustHold "2d.alienLkiOk" ((gAlienLki.permanentsOf p0).any fun o => o.name == "Alien" && o.status.plusOnePlusOne == 3) &&
  mustHold "2.replay" (replayOk #[gAlienLki])

#guard
  let p1 : PlayerId := ⟨1⟩
  let cascadeSpellDef : CardDef := {
    name := "P27i3 Cascade 3"
    manaCost := ManaCost.ofGeneric 3
    types := #[.sorcery]
  }
  let cheapInstDef : CardDef := {
    name := "P27i3 Cheap 1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
  }
  let gCasc0 := insertObject (insertObject gBase cheapInstDef p0 (.library p0)) cascadeSpellDef p0 .stack
  let cascSpellId := (gCasc0.objects.filter (·.name == cascadeSpellDef.name))[0]!.id
  let (gCascDeparted, _) := gCasc0.move cascSpellId (.graveyard p0) none (cause := some testCause)
  let gCascResolved :=
    gCascDeparted.applyTriggeredAbility p0 TriggeredAbility.onCastCascade (some cascSpellId)
  let cascadeLkiOk :=
    match gCascResolved.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := #[hitId], cleanup := .bottomExiledRandom .., .. }) =>
      q == p0 && (gCascResolved.object! hitId).name == cheapInstDef.name
    | _ => false
  -- Saga `applyChapterEffect` forwarding `sourceId` on a chapter that deals damage via `Effect`:
  let llSagaDef : CardDef := {
    name := "P27i3 Lifelink Saga"
    types := #[.enchantment]
    subtypes := #[.saga]
    keywords := #[Keyword.lifelink]
  }
  let gSaga0 := addPermanent gBase llSagaDef p0 p0
  let sagaId := (gSaga0.permanentsOf p0).find? (·.name == llSagaDef.name) |>.get!.id
  let chapterEff : Effect := Effect.dealDamage 2
  let gSagaChap := gSaga0.applyAbilityEffect p0 chapterEff #[.player p1] (some sagaId)
  let sagaSourceForwardedOk :=
    (gSagaChap.player p1).life == 18 &&
    (gSagaChap.player p0).life == 22
  -- `resolvingDamageSource?` does not widen to bare `resolvingContext`, while
  -- `resolvingMovedDamageSource?` and `resolvingDamageSourceEvent?` still resolve
  -- a departed `resolvingContext` source via `resolvingDepartedSourceId?`:
  let gLiveCtx := gBase.change (.pushContinuationFrame { resolvingContext := some (some p0BearId, p0) })
  let gDepCtx := gDepartedBear.change (.pushContinuationFrame { resolvingContext := some (some p0BearId, p0) })
  let contextDamageSourceScopeOk :=
    gLiveCtx.resolvingDamageSource?.isNone &&
    gDepCtx.resolvingDamageSource?.isNone &&
    (gDepCtx.resolvingMovedDamageSource?.map (·.id)) == some p0BearId &&
    (gDepCtx.resolvingDamageSourceEvent?.bind (·.id)) == some p0BearId
  mustHold "2d.cascadeLkiOk" cascadeLkiOk &&
  mustHold "2.replay" (replayOk #[gCascResolved]) &&
  mustHold "2d.sagaSourceForwardedOk" sagaSourceForwardedOk &&
  mustHold "2.replay" (replayOk #[gSagaChap]) &&
  mustHold "2d.sagaSourceForwardedOk" contextDamageSourceScopeOk

end Part5G40

end Phase27Item3EventAlignment

/-! ### Phase 27 Item 4: 2HG & multiplayer combat `Event.matchesTrigger` / `Core.matchTriggers`,
`Turns.lean` `.legendRuleOffThisTurn` / `.playFromExile` / `.declareBlockers`,
remaining `g.name` reads, and dead-helper retirement -/
section Phase27Item4EventAlignment

-- 1. CR 506.4c / 508.1 / 800.4i / 805.4a / 805.10:
--    2HG combat `Event.matchesTrigger` & `Core.matchTriggers` per-attacker (`attCtrl`) and
--    controller-scoped (`mAttackers`) triggers across teammates `⟨0⟩` and `⟨1⟩`, single-defender
--    `.creatureAttacksYouOrYourPlaneswalker` (CR 805.10b,e), and `Turns.lean`
--    `.legendRuleOffThisTurn` / `.playFromExile` / `.declareBlockers`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g2hg := mkTwoHeadedGiant27i4 2741
  let elfAtkWatcherDef : CardDef := {
    name := "P27i4 Elf Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .youAttack { body := Instruction.gainLifeFixed 1 } (grouping := .oncePerBatch),
      TriggeredAbility.mkTrigger (.youAttackWithSubtype .elf) { body := Instruction.gainLifeFixed 1 } (grouping := .oncePerBatch),
      TriggeredAbility.mkTrigger .creatureYouControlAttacks { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let defWatcherDef (nm : String) : CardDef := {
    name := nm
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .creatureAttacksYouOrYourPlaneswalker { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let elfCreatureDef : CardDef := {
    bear with
    name := "P27i4 Teammate Elf"
    subtypes := #[.elf]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisAttacks { body := Instruction.gainLifeFixed 1 }]
  }
  -- Teammate `p1` controls `elfAtkWatcherDef` and `elfCreatureDef`; defending team members `p2`
  -- and `p3` each control a `defWatcherDef`:
  let gCombat0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g2hg elfAtkWatcherDef p1 p1)
          elfCreatureDef p1 p1)
        (defWatcherDef "Def2") p2 p2)
      (defWatcherDef "Def3") p3 p3
  let p1ElfId := (gCombat0.permanentsOf p1).find? (·.name == elfCreatureDef.name) |>.get!.id
  -- `activePlayer` is `p0`, and `p1`'s creature `p1ElfId` is declared attacking `p2` in the shared
  -- `attackersDeclared p0` event:
  let gAtk :=
    ((gCombat0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gCombat0.turnNumber p0 #[
        (gCombat0.snapshot (gCombat0.object! p1ElfId), .player p2)
      ]))
  let p1AttackTriggersFired :=
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .thisAttacks) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .youAttack && w.ability.grouping == .oncePerBatch) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .youAttackWithSubtype .elf) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .creatureYouControlAttacks && w.ability.grouping == .perOccurrence)
  -- `.creatureAttacksYouOrYourPlaneswalker` queues for the attacked player `p2` ONLY, not `p3` (CR 805.10e):
  let singleDefenderTriggerOk :=
    gAtk.waitingTriggers.any (fun w => w.controller == p2 && w.pattern == .creatureAttacksYouOrYourPlaneswalker) &&
    !gAtk.waitingTriggers.any (fun w => w.controller == p3 && w.pattern == .creatureAttacksYouOrYourPlaneswalker)

  -- `Turns.lean`:
  --  * `.legendRuleOffThisTurn p2` is preserved by `clearTurnActivations` / `clearEOT` when `p2.lost`
  --    (CR 800.4i) and expired by `expireUntilNextTurnEffects p2`,
  --  * `startNextTurnCore` expires non-active living player `p3`'s `.playFromExile _ .untilEndOfTurn`
  --    permission at the end of the turn:
  let gTurns0 :=
    insertObject
      (g2hg.createEffect (.legendRuleOffThisTurn p2) (cause := some testCause))
      bear p2 .exile
  let exCardId := gTurns0.objects.back!.id
  let gTurns1 :=
    (gTurns0.createEffect
      (.permission (some p2) (.playFromExile exCardId { player := p2 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p3) (.playFromExile exCardId { player := p3 }) .untilEndOfTurn)
      (cause := some testCause)
  -- Mark `p2` as lost and advance to `p1` (final seat of Team A's shared turn):
  let gP2Lost :=
    (gTurns1.record (GameEvent.playerLost gTurns1.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).startNextTurn
  -- At the end of `p1`'s seat (`isSharedTurnFinalSeat == true`), `clearEOT` keeps `p2`'s
  -- `.legendRuleOffThisTurn p2` (since `p2.lost == true` per CR 800.4i), while `startNextTurnCore`
  -- expires living non-active `p3`'s `.playFromExile _ .untilEndOfTurn` and then
  -- `expireUntilNextTurnEffects p2` expires `p2`'s `.legendRuleOffThisTurn p2`:
  let gAfterClearEot := gP2Lost.clearEOT
  let legendKeptAcrossClearEot :=
    gAfterClearEot.hasActiveEffect (.legendRuleOffThisTurn p2)
  let gNextTurn := gP2Lost.startNextTurn
  let legendExpiredAndNonActivePermExpired :=
    !gNextTurn.hasActiveEffect (.legendRuleOffThisTurn p2) &&
    !gNextTurn.activeEffects.any (fun (_, eff) =>
      match eff with
      | .permission (some q) (.playFromExile _ _) .untilEndOfTurn => q == p3
      | _ => false)

  mustHold "1a.twoHgCombatTriggersOk" (p1AttackTriggersFired && singleDefenderTriggerOk) &&
  mustHold "1b.turnsLegendAndPlayFromExileOk" (legendKeptAcrossClearEot && legendExpiredAndNonActivePermExpired) &&
  mustHold "1.replay" (replayOk #[gAtk, gAfterClearEot, gNextTurn])

end Phase27Item4EventAlignment

/-! ### Phase 28 Item 1: Multi-departure `pendingIn` forwarding (`concedePlayersLoop` /
`leavePlayersWhoLostCore`), `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`,
unified `.restorePending` / `replacementChoiceValid`, and `Leaving` / `Movement` / `Core`
batch-cause & `.pending` hygiene -/
section Phase28Item1EventAlignment

-- 1. Multi-departure `pendingIn` forwarding in `leavePlayersWhoLost` and `concedePlayersLoop`,
--    `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`, and unified `.restorePending` /
--    `replacementChoiceValid` revalidation (CR 608.2c / 616.1 / 704.3–4 / 800.4a / 810.8a).
namespace Part5G42

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g3 := mkThreePlayer27i1 2811

-- 1c. `replacementChoiceValid`, `.restorePending` (`resumePoppedIfNoPrompt`), and
--     `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`:
private def gBase := addPermanent g3 bear p0 p0

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def missingId : ObjectId := ⟨999999⟩

private def rDrawValid : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some p0BearId }

private def rColorStale : ReplacementId := { kind := .asEntersChooseColor .red, object := some missingId }

private def rDrawSpec : ReplacementSpec := {
  id := rDrawValid
  source := some p0BearId, controller := some p0, affectedPlayer := p0
  kind := .replaceDraw p0 2 false
}

private def gWithDrawSpec := gBase.createEffect (.replacement rDrawSpec) (cause := some testCause)

#guard
  let p2 : PlayerId := ⟨2⟩
  -- 1a. Multi-departure `pendingIn` forwarding in `leavePlayersWhoLost`:
  --     Both `p1` and `p2` have lost (`lost == true, leftTheGame == false`), and `g.pending` is
  --     `.chooseDiscardCard p1 #[p2]` with 1 card in each of `p1`'s and `p2`'s hands.
  --     `p1`'s departure redirects `.chooseDiscardCard p1 #[p2]` to `.chooseDiscardCard p2 #[]`
  --     in `saved?`; `leavePlayersWhoLostCore` forwards `pendingIn := saved?` into `p2`'s
  --     departure, which redirects `.chooseDiscardCard p2 #[]` through `continueAfterDiscard`
  --     so `g.pending == .none` after both depart!
  let gLostBoth0 :=
    ((insertObject (insertObject (g3.change (.pushContinuationFrame { discardCountPerPlayer := 1 })) bear p1 (.hand p1))
      bear p2 (.hand p2)).record
      (GameEvent.playerLost g3.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost g3.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let gLostBoth1 := gLostBoth0.change (.pending (.resolutionChoice p1 (.chooseObjects {
    candidates := gLostBoth0.discardableHandIds p1
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain #[p2]
    acceptDiscardAlias := true })))
  let gAfterBothLostLeave := gLostBoth1.leavePlayersWhoLost
  let multiLostPendingInOk :=
    (gAfterBothLostLeave.player p1).leftTheGame &&
    (gAfterBothLostLeave.player p2).leftTheGame &&
    gAfterBothLostLeave.pending == .none
  -- 1b. Multi-departure `pendingIn` forwarding in 6-seat (3-team) 2HG `concedePlayersLoop`:
  --     Teammates `⟨0⟩` and `⟨1⟩` have `.discardChain #[⟨1⟩, ⟨2⟩]` on `⟨0⟩` active when `⟨0⟩`
  --     concedes (`mustApply _ ⟨0⟩ .concede`). `⟨0⟩`'s departure hands the discard chain off
  --     to `⟨1⟩` in `saved?`, and `concedePlayersLoop` forwards `pendingIn := saved?` to `⟨1⟩`'s
  --     departure, which hands it off to surviving opponent `⟨2⟩`!
  let p3 : PlayerId := ⟨3⟩
  let g2hg := mkSixSeatThreeTeams26i1 2812
  let g2hgDiscBase :=
    insertObject (insertObject (insertObject (g2hg.change (.pushContinuationFrame { discardCountPerPlayer := 1 }))
      bear p0 (.hand p0)) bear p1 (.hand p1)) bear p2 (.hand p2)
  let g2hgDisc0 := g2hgDiscBase.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := g2hgDiscBase.discardableHandIds p0
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain #[p1, p2]
    acceptDiscardAlias := true })))
  let g2hgAfterConcede := mustApply g2hgDisc0 p0 .concede
  let twoHgConcedePendingInOk :=
    (g2hgAfterConcede.player p0).leftTheGame &&
    (g2hgAfterConcede.player p1).leftTheGame &&
    (g2hgAfterConcede.stillInGame p2) &&
    (g2hgAfterConcede.stillInGame p3) &&
    (match g2hgAfterConcede.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] _ _ _, .. }) => q == p2
     | _ => false)
  let rConniveValid : ReplacementId := { kind := .extraDrawOnConnive, object := none }
  let rColorValid : ReplacementId := { kind := .asEntersChooseColor .red, object := some p0BearId }
  let rCopyValid : ReplacementId := { kind := .entersAsCopyCreatureUntilEot p0BearId, object := some p0BearId }
  let rCopyStale : ReplacementId := { kind := .entersAsCopyCreatureUntilEot missingId, object := some p0BearId }
  let replacementChoiceValidOk :=
    gWithDrawSpec.replacementChoiceValid p0 #[rDrawValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rConniveValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rColorValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rCopyValid] &&
    !gWithDrawSpec.replacementChoiceValid p0 #[rColorStale] &&
    !gWithDrawSpec.replacementChoiceValid p0 #[rCopyStale]
  mustHold "1a.multiLostPendingInOk" multiLostPendingInOk &&
  mustHold "1.replay" (replayOk #[gAfterBothLostLeave]) &&
  mustHold "1b.twoHgConcedePendingInOk" twoHgConcedePendingInOk &&
  mustHold "1.replay" (replayOk #[g2hgAfterConcede]) &&
  mustHold "1c.replacementChoiceValidOk" replacementChoiceValidOk

#guard
  -- When `.restorePending (.chooseReplacement p0 #[rColorStale]) true` runs and all choices are
  -- filtered out (`valid.isEmpty`), or when `.restorePending (.resolutionChoice p1 (.payProposalCost p0BearId .sacrificeArtifactOrCreature))`
  -- runs with `g.proposedSpell.isNone` and no legal sacrifice candidates, `resumePoppedIfNoPrompt`
  -- pops `outerPendingReplacements` and immediately executes the popped continuation
  -- (`.continueInterpreter { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }`):
  let gRestorePopped0 :=
    (gWithDrawSpec.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[rColorStale])))
    ]).runUntilIdleOrPrompt 0
  let gRestoreCostNoProp :=
    (gWithDrawSpec.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pushTask (.work (.restorePending (.resolutionChoice p1 (.payProposalCost p0BearId .sacrificeArtifactOrCreature))))
    ]).runUntilIdleOrPrompt 0
  let restorePoppedImmediateOk :=
    gRestorePopped0.tasks.isEmpty &&
    gRestorePopped0.pending == .scry p0 1 &&
    gRestoreCostNoProp.tasks.isEmpty &&
    gRestoreCostNoProp.pending == .scry p0 1
  -- When `checkSBACountedWithLeaves` causes `p1` (at 0 life) to lose and leave while `p0` had
  -- `.scry p0 1` saved in `savedIn`, it defers `restoreSavedPostLeave` until the end of the SBA fixpoint:
  let gSbaDefer0 :=
    (gWithDrawSpec.change (.pushContinuationFrame {})).loseLife p1 20 (cause := some testCause)
  let (gSbaDefer1, _, _) := gSbaDefer0.checkSBACountedWithLeaves (savedIn := some (.scry p0 1))
  let sbaDeferredRestoreOk :=
    (gSbaDefer1.player p1).leftTheGame &&
    gSbaDefer1.pending == .scry p0 1
  mustHold "1c.restorePoppedImmediateOk" restorePoppedImmediateOk &&
  mustHold "1.replay" (replayOk #[gRestorePopped0]) &&
  mustHold "1.replay" (replayOk #[gRestoreCostNoProp]) &&
  mustHold "1c.sbaDeferredRestoreOk" sbaDeferredRestoreOk &&
  mustHold "1.replay" (replayOk #[gSbaDefer1])

end Part5G42

-- 2. `Leaving.redirectPendingAfterLeave` (`.discardChain`, `.bottomExiledRandom`),
--    `orderBottomInCleanup`, `Decisions` `.orderInto` (`moveIdsInOrder`), `Movement.finishChosenSacrifices`,
--    and `Core.applyBlackGateUnblockable` batch-cause & `.pending` hygiene.
namespace Part5G43

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

-- 2e. `Movement.finishChosenSacrifices`: when `g.pending == .none` before calling
--     `finishChosenSacrifices`, it does not emit a redundant `.engine _ (.pending .none)` event:
private def gSac0 := addPermanent miniAfterDraw bear p0 p0

private def sacBearId := (gSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  let g3 := mkThreePlayer27i1 2815
  -- 2a. `redirectPendingAfterLeave` `.discardChain #[]` on `p1` clears `g.pending` to `.none`
  --     so a follow-up `.interp` task opens `.scry p0 1` without being clobbered:
  let gDiscLast0 :=
    let g := insertObject g3 bear p1 (.hand p1)
    g.changes #[
      .pushContinuationFrame { discardCountPerPlayer := 1 },
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pending (.resolutionChoice p1 (.chooseObjects {
        candidates := g.discardableHandIds p1
        prompt := "discard a card"
        policy := .range 1 1 false
        defaultPick := .last 1
        action := .discardChain #[]
        acceptDiscardAlias := true }))]
  let gDiscLastAfterLeave := gDiscLast0.playerLeavesGame p1
  let discLastContOk :=
    (gDiscLastAfterLeave.player p1).leftTheGame &&
    gDiscLastAfterLeave.pending == .scry p0 1
  -- 2b. `redirectPendingAfterLeave` Gríma `.bottomExiledRandom`: when `p1` leaves while prompted with
  --     `.castDuringResolution { eligible := #[grimaCardId], cleanup := .bottomExiledRandom p0 #[ex1, ex2], .. }`,
  --     the exiled cards open `.resolveRandom (.orderInto #[ex1, ex2, grimaCardId] (.library p0) (some testCause))`:
  let gGrimaHand :=
    insertObject (insertObject (insertObject g3 bear p0 (.hand p0)) bear p0 (.hand p0)) bear p0 (.hand p0)
  let hIds := (gGrimaHand.player p0).hand
  let (gGrimaM1, grimaCardId) := gGrimaHand.move hIds[0]! .exile none (cause := some testCause)
  let (gGrimaM2, ex1) := gGrimaM1.move hIds[1]! .exile none (cause := some testCause)
  let (gGrima0, ex2) := gGrimaM2.move hIds[2]! .exile none (cause := some testCause)
  let gGrima1 :=
    (gGrima0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.castDuringResolution {
        eligible := #[grimaCardId]
        withoutPaying := true
        acceptSingle := true
        cleanup := .bottomExiledRandom p0 #[ex1, ex2] })))
  let gGrimaAfterLeave := gGrima1.playerLeavesGame p1
  let grimaOrderRandomOk :=
    gGrimaAfterLeave.pending ==
      .resolveRandom (.orderInto #[ex1, ex2, grimaCardId] (.library p0) (some testCause))
  -- 2c. `orderBottomInCleanup`:
  --     * When `p1` leaves with `wasAbortedProposal == true`, `postCastCleanup := some (.cascadeBottom p0 ex1 #[ex2])`,
  --       and `g.pending == .activateManaAbilities p1` (`curPending == .none`), `orderBottomInCleanup`
  --       opens `.resolveRandom (.orderInto #[ex2, ex1] (.library p0) (some testCause))`:
  let gOrdClean0 := insertObject gGrima0 bear p1 (.hand p1)
  let p1HandId := (gOrdClean0.player p1).hand.back!
  let propP1 : ProposedSpell := {
    caster := p1, cost := default, spellId := p1HandId, original := gOrdClean0.object! p1HandId
  }
  let gOrdClean1 :=
    (gOrdClean0.change (.pushContinuationFrame {})).changes #[
      .pending (.activateManaAbilities p1),
      .proposedSpell (some propP1),
      .postCastCleanup (some (.cascadeBottom p0 ex1 #[ex2]))
    ]
  let gOrdCleanAfterLeave := gOrdClean1.playerLeavesGame p1
  let orderBottomCleanupOk :=
    gOrdCleanAfterLeave.pending ==
      .resolveRandom (.orderInto #[ex2, ex1] (.library p0) (some testCause))
  -- 2d. `supplyOrder` on `.orderInto #[ex2, ex1] (.library p0) (some testCause)` batches both
  --     `.moved` events under one `BatchId` with `cause == some testCause`:
  let preSupplyEvCount := gOrdCleanAfterLeave.events.size
  let gLookedResolved :=
    match gOrdCleanAfterLeave.supplyOrder #[ex2, ex1] with
    | .ok g' => g'
    | .error e => panic! e
  let movedBottomEvents := (gLookedResolved.events.extract preSupplyEvCount gLookedResolved.events.size).filter fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .exile (.library _) ..)) _ _ => true
    | _ => false
  let lookedBottomBatchOk :=
    movedBottomEvents.size == 2 &&
    match movedBottomEvents[0]!, movedBottomEvents[1]! with
    | .rules _ _ c1 b1, .rules _ _ c2 b2 =>
      b1.isSome && b1 == b2 && c1 == testCause && c2 == testCause
    | _, _ => false
  let preEvCount := gSac0.events.size
  let gSacDone := gSac0.finishChosenSacrifices #[sacBearId]
  let noRedundantPendingNoneOk :=
    gSacDone.pending == .none &&
    !(gSacDone.events.extract preEvCount gSacDone.events.size).any (fun ev =>
      ev == .engine gSacDone.turnNumber (.pending .none) none)
  mustHold "2a.discLastContOk" discLastContOk &&
  mustHold "2.replay" (replayOk #[gDiscLastAfterLeave]) &&
  mustHold "2b.grimaOrderRandomOk" grimaOrderRandomOk &&
  mustHold "2.replay" (replayOk #[gGrimaAfterLeave]) &&
  mustHold "2c.orderBottomCleanupOk" orderBottomCleanupOk &&
  mustHold "2d.lookedBottomBatchOk" lookedBottomBatchOk &&
  mustHold "2.replay" (replayOk #[gOrdCleanAfterLeave]) &&
  mustHold "2.replay" (replayOk #[gLookedResolved]) &&
  mustHold "2e.noRedundantPendingNoneOk" noRedundantPendingNoneOk &&
  mustHold "2.replay" (replayOk #[gSacDone])

#guard
  -- 2f. `Core.applyBlackGateUnblockable` stamps `cause := some effCause` from `allocDelayedCause`:
  let gBg0 :=
    (gSac0.change (.pushContinuationFrame { resolvingContext := some (some sacBearId, p0) })).applyBlackGateUnblockable
      sacBearId p1
  let bgCauseOk :=
    gBg0.events.any fun ev =>
      match ev with
      | .rules _ (.continuousEffect (.created _ (.cantBeBlockedByPlayerUntilEot _ _))) (.oneShotEffect _ src ctrl) _ =>
        src == some sacBearId && ctrl == some p0
      | _ => false
  mustHold "2f.bgCauseOk" bgCauseOk &&
  mustHold "2.replay" (replayOk #[gBg0])

end Part5G43

end Phase28Item1EventAlignment

end Mtg.Engine.EventTests
