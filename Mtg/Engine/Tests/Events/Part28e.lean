import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 62 Item 4: no-mana-cost `flashbackUntilEot` without `freeSelf`/`freeRG` stacking,
kicking Sneak/Beam-Me-Up & `announceAdditionalCost` Beam Me Up, `castSpell` stack-granted
Kicker/Gift/Teamwork/Impending, `proposedSpellKeywords` face-down Morph masking, `announceKicker`
precedence, `prop.origPerm` update on Morph/Impending, `isForcedWithoutManaCostProposal` on
`.alternative "pay life"`, Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace`, `castFreeCopy`/
`castAsPartOfResolution` unpayable `payLifeEqualManaValue` & `extraGenericCost`/`anyMana`/`budget`,
tightened Widow/Moonstone/`mayCastExiledElseDamage`/`execStack .mayCastOrPlay`/`grantPlayPermToMoved`,
`maxCastManaValue?` across `applyKickerToProposed false`/`finishProposedSpellCosts`/`discardForDraw`
(`findObject?` safety)/`.mayCastCards` `impendingOk`/`Agent.choose` `.chooseX`, and
`.moonstoneMayExile`/`discardToMaxHandSize`/`.endStepGraveReturn` `isDiscardableCard` -/
section Phase62Item4EventAlignment

namespace Part28aG4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4b. `castSpell` stack-granted Kicker, `proposedSpellKeywords` face-down Morph masking,
--     `announceKicker` Kicker+Morph log precedence, `prop.origPerm` update on Morph/Impending,
--     and `isForcedWithoutManaCostProposal` on `.alternative "pay life"`!
private def plainSorcDef : CardDef := {
  name := "P62i4 PlainSorc", manaCost := ManaCost.ofGeneric 1, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- Choosing Morph from exile updates `prop.origPerm` to `morphPerm` (preserving `anyMana`)!
private def morphOnlyDef : CardDef := {
  creature "P62i4 MorphOnly" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

-- Free copy with `anyMana := true, extraGenericCost := 2` and `budget := 3` on `{X}{G}` spell:
private def xGreenDef : CardDef := {
  name := "P62i4 XGreen", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

#guard
  -- 4a. No-mana-cost `flashbackUntilEot` without `freeSelf` stacking, kicking Beam Me Up,
  --     and `announceAdditionalCost` Beam Me Up!
  let noMcFreeDef : CardDef := {
    name := "P62i4 NoMcFree", manaCost := ManaCost.empty, types := #[.sorcery]
    staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gNoMc0 := insertObject g0 noMcFreeDef p0 (.graveyard p0)
  let noMcId := (gNoMc0.player p0).graveyard.back!
  let gNoMcFb := gNoMc0.createEffect (ContinuousEffectSpec.flashbackUntilEot noMcId) (cause := some testCause)
  let thaliaTaxDef : CardDef := {
    name := "P62i4 ThaliaTax", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))
    ]
  }
  let gyStaticPlayDef : CardDef := {
    name := "P62i4 GyPlayLord", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .sorcery) false))
    ]
  }
  let gNoMcFbTax := addPermanent gNoMcFb thaliaTaxDef p0 p0
  let noMcCastErr :=
    match gNoMcFb.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let noMcTaxCastErr :=
    match gNoMcFbTax.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let gNoMcStaticGyTax := addPermanent gNoMcFbTax gyStaticPlayDef p0 p0
  let gNoMcStaticGyProp := mustApply gNoMcStaticGyTax p0 (.cast noMcId)
  -- Kicking a Beam Me Up spell preserves Beam Me Up mana cost `{1}` + kicker `{2}` = `{3}` (NOT raw face `{5}` + `{2}`)!
  let kickBmuDef : CardDef := {
    name := "P62i4 KickBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let addCostBmuDef : CardDef := {
    name := "P62i4 AddCostBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1)]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gKBmu0 := addPermanent (insertObject g0 kickBmuDef p0 (.graveyard p0)) bear p0 p0
  let kbBearId := (gKBmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gKBmuProp := mustApply gKBmu0 p0 (.castWithBeamMeUp (gKBmu0.player p0).graveyard.back! kbBearId)
  let gKBmuKicked := mustApply gKBmuProp p0 (.announceKicker true)
  let gABmu0 :=
    insertObject (addPermanent (insertObject g0 addCostBmuDef p0 (.graveyard p0)) bear p0 p0)
      forest p0 (.hand p0)
  let abBearId := (gABmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gABmuProp := mustApply gABmu0 p0 (.castWithBeamMeUp (gABmu0.player p0).graveyard.back! abBearId)
  let gABmuGen := mustApply gABmuProp p0 (.chooseAdditionalCost true)
  let fbAndBmuCostOk :=
    mustHold "4a_noMcEmpty" (gNoMcFb.playManaCost (gNoMcFb.object! noMcId) noMcFreeDef == ManaCost.empty) &&
    mustHold "4a_noMcFbBlocked"
      (!gNoMcFb.mayPlayFromGraveyard p0 (gNoMcFb.object! noMcId) &&
        !gNoMcFb.canCastFrontFace p0 (gNoMcFb.object! noMcId) &&
        noMcCastErr && noMcTaxCastErr) &&
    mustHold "4a_noMcStaticGyTax"
      (gNoMcStaticGyProp.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold "4a_kickBmu" (gKBmuKicked.proposedSpell.any (fun pr => pr.cost.manaValue == 3)) &&
    mustHold "4a_addCostBmu" (gABmuGen.proposedSpell.any (fun pr => pr.cost.manaValue == 3))
  mustHold "4a_fbAndBmuCost" fbAndBmuCostOk &&
  mustHold "4.replay"
    (replayOk #[gNoMcFb]) &&
  mustHold "4.replay"
    (replayOk #[gNoMcStaticGyProp]) &&
  mustHold "4.replay"
    (replayOk #[gKBmuKicked]) &&
  mustHold "4.replay"
    (replayOk #[gABmuGen])

#guard
  let stackKickLord : CardDef := {
    name := "P62i4 StackKickLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.kicker (CostSpec.ofGeneric 1)])
    ]
  }
  let gStKick0 := insertObject (addPermanent g0 stackKickLord p0 p0) plainSorcDef p0 (.hand p0)
  let gStKickProp := mustApply gStKick0 p0 (.cast (gStKick0.player p0).hand.back!)
  -- Face-down Morph spell whose front face has `.teamwork 2`: `proposedSpellKeywords` masks it!
  let morphTwDef : CardDef := {
    creature "P62i4 MorphTw" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2), .teamwork 2]
  }
  let gMTw0 := addPermanent (insertObject g0 morphTwDef p0 (.hand p0)) bear p0 p0
  let gMTwProp := mustApply gMTw0 p0 (.cast (gMTw0.player p0).hand.back!)
  let gMTwFaceDown := mustApply gMTwProp p0 (.announceAlternativeCast true)
  -- Spell with BOTH `.kicker` and `.morph`: Morph prompts first via `.chooseAlternativeCast`,
  -- declining Morph advances to `.chooseKicker`, and `announceKicker true` logs `"kicks the spell"`!
  let kickMorphDef : CardDef := {
    creature "P62i4 KickMorph" (ManaCost.ofGeneric 2) #[.bear] 2 2 with
    keywords := #[.kicker (CostSpec.ofGeneric 1), .morph (CostSpec.ofGeneric 2)]
  }
  let gKM0 := insertObject g0 kickMorphDef p0 (.hand p0)
  let gKMProp := mustApply gKM0 p0 (.cast (gKM0.player p0).hand.back!)
  let gKMDeclMorph := mustApply gKMProp p0 (.announceAlternativeCast false)
  let gKMAccept := mustApply gKMDeclMorph p0 (.announceKicker true)
  let gExM0 := insertObject g0 morphOnlyDef p0 .exile
  let exMId := (gExM0.objects.filter (·.zone == .exile)).back!.id
  let gExMPerm :=
    gExM0.createEffect (.permission (some p0) (.playFromExile exMId { player := p0, anyMana := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gExMProp := mustApply gExMPerm p0 (.cast exMId)
  let gExMMorph := mustApply gExMProp p0 (.announceAlternativeCast true)
  -- `.alternative "pay life"` (`castFreeCopy`) and forced resolution `.alternative "permission"`
  -- both set `isForcedWithoutManaCostProposal == true`:
  let gPayLifeM :=
    gExM0.createEffect
      (.permission (some p0) (.playFromExile exMId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gPayLifeMProp :=
    mustApply (gPayLifeM.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[exMId] 10 1))))) p0 (.cast exMId)
  let gPayLifeResProp := gPayLifeM.castAsPartOfResolution p0 exMId (withoutManaCost := false)
  let stackKwAndPermOk :=
    mustHold "4b_stKick" (gStKickProp.pending == .chooseKicker p0) &&
    mustHold "4b_mTwPending" (gMTwFaceDown.pending == .activateManaAbilities p0) &&
    mustHold "4b_mTwMasked" (!(gMTwFaceDown.proposedSpellKeywords gMTwFaceDown.proposedSpell.get!
        (gMTwFaceDown.object! gMTwFaceDown.proposedSpell.get!.spellId)).any (fun | .teamwork _ => true | _ => false)) &&
    mustHold "4b_kmMorphFirst" (gKMProp.pending == .chooseAlternativeCast p0 .morph && gKMDeclMorph.pending == .chooseKicker p0) &&
    mustHold "4b_kmLogKick" (gKMAccept.log.any (fun s => (s.splitOn "kicks the spell").length > 1)) &&
    mustHold "4b_kmNoFd" (!gKMAccept.log.any (fun s => (s.splitOn "casts the spell face down").length > 1) &&
      !(gKMAccept.object! gKMAccept.proposedSpell.get!.spellId).status.faceDown) &&
    mustHold "4b_exMMorphPerm" (gExMMorph.proposedSpell.any (fun pr => pr.origPerm.any (·.anyMana))) &&
    mustHold "4b_payLifeForced" (gPayLifeMProp.proposedSpell.any (gPayLifeMProp.isForcedWithoutManaCostProposal)) &&
    mustHold "4b_resPermForced" (gPayLifeResProp.proposedSpell.any (gPayLifeResProp.isForcedWithoutManaCostProposal))
  mustHold "4b_stackKwAndPerm" stackKwAndPermOk &&
  mustHold "4.replay"
    (replayOk #[gStKickProp]) &&
  mustHold "4.replay"
    (replayOk #[gMTwFaceDown]) &&
  mustHold "4.replay"
    (replayOk #[gKMAccept]) &&
  mustHold "4.replay"
    (replayOk #[gExMMorph]) &&
  mustHold "4.replay"
    (replayOk #[gPayLifeMProp])

#guard
  -- 4c. Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace` Beam-Me-Up-only graveyard rejection!
  let bmuGrantorDef : CardDef := {
    name := "P62i4 BmuLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.beamMeUp (CostSpec.ofGeneric 2)])
    ]
  }
  let gBmuL6 := insertObject (addPermanent g0 bmuGrantorDef p0 p0) plainSorcDef p0 (.graveyard p0)
  let bmuL6Id := (gBmuL6.player p0).graveyard.back!
  let bmuL6Obj := gBmuL6.object! bmuL6Id
  -- PR #726 review (Comment 4): an active `.playFromExile` permission must NOT make
  -- `canCastFrontFace` authorize a printed front-face cast from the graveyard!
  let gBmuL6ExPerm :=
    gBmuL6.createEffect
      (.permission (some p0) (.playFromExile bmuL6Id { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let bmuL6ExPermCastErr :=
    match gBmuL6ExPerm.apply p0 (.cast bmuL6Id) with
    | .error _ => true
    | .ok _ => false
  let beamMeUpL6Ok :=
    (gBmuL6.effectiveBeamMeUpCost? p0 bmuL6Obj).any (fun c => c.mana == ManaCost.ofGeneric 2) &&
    gBmuL6.mayPlayFromGraveyard p0 bmuL6Obj &&
    !gBmuL6.canCastFrontFace p0 bmuL6Obj &&
    gBmuL6ExPerm.mayPlayFromGraveyard p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    !gBmuL6ExPerm.canCastFrontFace p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    bmuL6ExPermCastErr
  mustHold "4c_beamMeUpL6" beamMeUpL6Ok &&
  mustHold "4.replay"
    (replayOk #[gBmuL6]) &&
  mustHold "4.replay"
    (replayOk #[gBmuL6ExPerm])

#guard
  -- 4d. `castDuringResolution` / `castAsPartOfResolution` unpayable `payLifeEqualManaValue`
  --     rejection + `extraGenericCost`/`anyMana`/`budget`, plus tightened Widow / Moonstone /
  --     `mayCastOrPlay` (`castNow := true`) / `grantPlayPermToMoved`!
  let mv5SorcDef : CardDef := {
    name := "P62i4 MvFive", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLowLifePre := (insertObject g0 mv5SorcDef p0 (.hand p0)).loseLife p0 18
  let (gLowLife0, lowExId) :=
    gLowLifePre.move (gLowLifePre.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gLowLifePerm :=
    gLowLife0.createEffect
      (.permission (some p0) (.playFromExile lowExId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gLowResCast := gLowLifePerm.castAsPartOfResolution p0 lowExId (withoutManaCost := false)
  let gLowCopyPrompt := gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[lowExId] 10 1))))
  let lowCopyErr :=
    match gLowCopyPrompt.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gLowMayCards :=
    gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[lowExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
    })))
  let lowMayCardsErr :=
    match gLowMayCards.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gFreeTax0 := insertObject g0 xGreenDef p0 .exile
  let ftExId := (gFreeTax0.objects.filter (·.zone == .exile)).back!.id
  let gFreeTaxPerm :=
    gFreeTax0.createEffect
      (.permission (some p0) (.playFromExile ftExId
        { player := p0, withoutManaCost := true, anyMana := true, extraGenericCost := 2, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gFreeTaxCast :=
    mustApply (gFreeTaxPerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[ftExId] 3 1))))) p0 (.cast ftExId)
  -- `grantPlayPermToMoved` with `maxCasts? == some 0` skips grant; Morph-land gets cast perm!
  let morphLandDef : CardDef := {
    name := "P62i4 MorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gZeroGrant :=
    (insertObject g0 plainSorcDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, maxCasts? := some 0 } } } #[]
  let gMorphLandGrant :=
    (insertObject g0 morphLandDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  -- `mayCastOrPlay` (`castNow := true`) threads `maxMv?`:
  let gElseMaxMv :=
    (insertObject g0 xGreenDef p0 .exile).applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false,
              castNow := true,
              maxTotalManaValue? := some (.const 3) }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let copyAndGrantSpecsOk :=
    gLowResCast.pending == .none && gLowResCast.stack.isEmpty &&
    lowCopyErr && lowMayCardsErr &&
    gFreeTaxCast.proposedSpell.any (fun pr =>
      pr.cost == ManaCost.ofGeneric 2 &&
      pr.origPerm.any (fun pm => pm.anyMana && pm.extraGenericCost == 2) &&
      pr.maxCastManaValue? == some 3) &&
    !(gZeroGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gMorphLandGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (match gElseMaxMv.pending with | .resolutionChoice _ (.castDuringResolution { maxManaValue? := some 3, .. }) => true | _ => false)
  mustHold "4d_copyAndGrantSpecs" copyAndGrantSpecsOk &&
  mustHold "4.replay"
    (replayOk #[gFreeTaxCast]) &&
  mustHold "4.replay"
    (replayOk #[gZeroGrant]) &&
  mustHold "4.replay"
    (replayOk #[gMorphLandGrant])

#guard
  -- 4e. `maxCastManaValue?` across `applyKickerToProposed false`, `finishProposedSpellCosts`,
  --     `discardForDraw` (`findObject?` safety), `castDuringResolution` `impendingOk`, and `Agent.choose` `.chooseX`!
  let gMorphMax3 :=
    (insertObject g0 morphOnlyDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let mm3Id := (gMorphMax3.objects.filter (·.zone == .exile)).back!.id
  let gMorphMax3Prompt :=
    gMorphMax3.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[mm3Id]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))
  let gMorphMax3Prop :=
    match gMorphMax3Prompt.apply p0 (.cast mm3Id) with
    | .ok g => g
    | .error e => panic! s!"gMorphMax3Prop failed: {e}"
  let declineFrontOverMaxErr :=
    match gMorphMax3Prop.apply p0 (.announceAlternativeCast false) with | .error _ => true | .ok _ => false
  -- `discardForDraw` missing `prop.spellId` reverses cleanly without panicking on `g.object!`!
  let discSpellDef : CardDef := {
    name := "P62i4 DiscSpell", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gDiscSafe0 := insertObject (insertObject g0 forest p0 (.hand p0)) discSpellDef p0 (.hand p0)
  let discForestId := (gDiscSafe0.player p0).hand[0]!
  let gDiscProp := mustApply (mustApply gDiscSafe0 p0 (.cast (gDiscSafe0.player p0).hand.back!)) p0 (.chooseAdditionalCost false)
  let gDiscPay := mustApply gDiscProp p0 .pay
  let discSpellId := gDiscPay.proposedSpell.get!.spellId
  let discSpellSnap := gDiscPay.snapshot (gDiscPay.object! discSpellId)
  let gDiscMissingSpell := gDiscPay.record (GameEvent.ceasedToExist gDiscPay.turnNumber discSpellSnap (cause := testCause))
  let gDiscReversed := mustApply gDiscMissingSpell p0 (.discard discForestId)
  -- `castDuringResolution` `defaultChoiceAction` rejects Impending whose front-face MV exceeds `maxMv?`:
  let impMv5Def : CardDef := {
    creature "P62i4 ImpMv5" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 1)]
  }
  let gImpMax3 :=
    (insertObject g0 impMv5Def p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let impMax3Id := (gImpMax3.objects.filter (·.zone == .exile)).back!.id
  let impMax3Default :=
    defaultChoiceAction gImpMax3 p0 (.castDuringResolution {
      eligible := #[impMax3Id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      maxManaValue? := some 3
      defaultTryCast := true
      agentTryCast := true
    })
  -- `Agent.choose` `.chooseX` clamps `X` to `maxCastManaValue?`!
  let gAgentX0 :=
    (insertObject g0 xGreenDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0
        #[{ mana := .colored .green }, { mana := .colorless }, { mana := .colorless },
          { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let axId := (gAgentX0.objects.filter (·.zone == .exile)).back!.id
  let gAgentXProp :=
    match (gAgentX0.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[axId]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))).apply p0 (.cast axId) with
    | .ok g => g
    | .error e => panic! s!"gAgentXProp failed: {e}"
  let agentXPick? := Agent.choose gAgentXProp p0
  let maxMvSafetyOk :=
    declineFrontOverMaxErr &&
    gDiscReversed.proposedSpell.isNone && gDiscReversed.pending == .none &&
    (match impMax3Default with | .decline => true | _ => false) &&
    (match agentXPick? with
     | some (.chooseX x) => x ≤ 2 && (gAgentXProp.apply p0 (.chooseX x)).isOk
     | _ => false)
  mustHold "4e_maxMvSafety" maxMvSafetyOk &&
  mustHold "4.replay"
    (replayOk #[gDiscReversed])

#guard
  -- 4f. Moonstone optional exile, `discardToMaxHandSize`/`discardCleanupIds`, and `.endStepGraveReturn`
  --     all enforce `isDiscardableCard`!
  let (gTokGy0, gyTokObj) := g0.createOneToken p0 bear (cause := some testCause)
  let (gTokGy, gyTokId) := gTokGy0.move gyTokObj.id (.graveyard p0) none (cause := some testCause)
  let gMoonstoneTok :=
    gTokGy.runInstruction { controller := p0, triggerSubjectId := some gyTokId }
      (.optional .you none
        (.moveZone .triggerSubject .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } })
        .noop)
  let moonstoneTokErr :=
    gMoonstoneTok.pending == .none &&
    !gMoonstoneTok.objects.any (·.zone == .exile) &&
    gMoonstoneTok.log.any (·.contains "no longer in your graveyard")
  let gEndStepTokRet := gTokGy.resolveDelayedTrigger p0 (.endStepGraveReturn gyTokId p0) testCause
  -- 7 real cards + 1 token in hand (hand size limit 7): `discardToMaxHandSize` discards 0 cards!
  let gHand7Real := Id.run do
    let mut g := g0
    for _ in [0:7] do
      g := insertObject g forest p0 (.hand p0)
    return g
  let (gHand7PlusTok0, hTokObj) := gHand7Real.createOneToken p0 bear (cause := some testCause)
  let (gHand7PlusTok, _) := gHand7PlusTok0.move hTokObj.id (.hand p0) none (cause := some testCause)
  let gAfterCleanup := gHand7PlusTok.discardToMaxHandSize
  let discardableCardOk :=
    moonstoneTokErr &&
    !(gEndStepTokRet.permanentsOf p0).any (·.printed.isToken) &&
    (gHand7PlusTok.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).graveyard.isEmpty
  mustHold "4f_discardableCard" discardableCardOk &&
  mustHold "4.replay"
    (replayOk #[gEndStepTokRet]) &&
  mustHold "4.replay"
    (replayOk #[gAfterCleanup])

end Part28aG4


end Phase62Item4EventAlignment

/-! ### Phase 5 Review Regression: `stopDepth` tracking across bottom-driver insertions & prefix edits -/
section Phase5StopDepthRegression

namespace Part28aG5

private def p0 : PlayerId := ⟨0⟩

private def g0 := miniAfterDraw

private def fA : TaskFrame := .work (.logMessage "outer-A")

private def fB : TaskFrame := .work (.logMessage "outer-B")

private def gAB := g0.changes #[.pushTask fA, .pushTask fB]

private def expectedAB := #[.driver (.receivePriority p0), fA, fB]

#guard
  -- 1. `finishPostCast`, `finishPostLoyaltyActivated`, and `completeTurnFaceUp` with
  --    pre-existing `[A, B]` (no control owner) insert `.driver (.receivePriority p0)`
  --    at index 0 without popping `B`!
  let gPostCast := gAB.finishPostCast p0 (grantPriority := true)
  let gPostLoy := gAB.finishPostLoyaltyActivated p0 "TestSrc"
  let gFaceDown0 := insertObject gAB bear p0 (.hand p0)
  let fdHandId := (gFaceDown0.player p0).hand.back!
  let (gFaceDown1, fdId) :=
    gFaceDown0.move fdHandId .battlefield (some p0) (faceDown? := some true) (cause := some testCause)
  let gFaceUp := gFaceDown1.completeTurnFaceUp p0 fdId
  let postCastNoPopOk :=
    gPostCast.tasks == expectedAB &&
    !gPostCast.log.contains "outer-B" &&
    !gPostCast.log.contains "outer-A" &&
    gPostLoy.tasks == expectedAB &&
    !gPostLoy.log.contains "outer-B" &&
    gFaceUp.tasks == expectedAB &&
    !gFaceUp.log.contains "outer-B"
  -- 2. Nested `runUntilIdleOrPrompt` (`stopDepth = 2`) where a popped frame above `stopDepth`
  --    calls `ensureControlOwner` (`.insertTask 0 (.driver (.receivePriority p0))`):
  --    `stop` must shift `2 -> 3` so `B` (now at index 2) is NOT popped!
  let gMidInsert0 := gAB.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gMidInsert := gMidInsert0.runUntilIdleOrPrompt 2
  let midInsertNoPopOk :=
    gMidInsert.tasks == expectedAB &&
    !gMidInsert.log.contains "outer-B" &&
    !gMidInsert.log.contains "outer-A"
  -- 3. `runTurnStep` on `[A, .proposalScope .., B]` where `.beginStep .upkeep` clears
  --    the proposal scope below `base` without popping `B` or `A`:
  let gTurn0 := ((g0.pushTask fA).pushProposalScope p0 (.spell false)).pushTask fB
  let gTurn1 := gTurn0.runTurnStep (.beginStep .upkeep)
  let turnStopOk :=
    gTurn1.tasks == #[fA, fB] &&
    !gTurn1.log.contains "outer-B" &&
    !gTurn1.log.contains "outer-A"
  mustHold "p5_postCastNoPop" postCastNoPopOk &&
  mustHold "p5.replay"
    (replayOk #[gPostCast]) &&
  mustHold "p5.replay"
    (replayOk #[gPostLoy]) &&
  mustHold "p5.replay"
    (replayOk #[gFaceUp]) &&
  mustHold "p5_midInsertNoPop" midInsertNoPopOk &&
  mustHold "p5.replay"
    (replayOk #[gMidInsert]) &&
  mustHold "p5_turnStop" turnStopOk &&
  mustHold "p5.replay"
    (replayOk #[gTurn1])

#guard
  -- 4. Direct live `Game.taskStopDepths` / `withProtectedTaskPrefix` / `pushStopDepth`
  --    semantics across `.insertTask`, `.clearProposalScope`, and nested clamping:
  let (gShiftIns, stopIns, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 0 (.driver .finishResolution)), ())
  let (gShiftAt, stopAt, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 2 (.work (.logMessage "above-stop"))), ())
  let gShiftScope0 := (gAB.pushProposalScope p0 (.spell false)).pushTask (.work (.logMessage "top"))
  let (gShiftScope1, stopScopeBelow, _) :=
    let g1 := (gShiftScope0.pushStopDepth 3).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let (gShiftScope2, stopScopeAt, _) :=
    let g1 := (gShiftScope0.pushStopDepth 2).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let clampStop := ((gAB.pushStopDepth 2).pushStopDepth 0).activeStopDepth
  let liveStopDepthOk :=
    stopIns == 3 && gShiftIns.taskStopDepths.isEmpty &&
    stopAt == 2 && gShiftAt.taskStopDepths.isEmpty &&
    stopScopeBelow == 2 && gShiftScope1.taskStopDepths.isEmpty &&
    stopScopeAt == 2 && gShiftScope2.taskStopDepths.isEmpty &&
    clampStop == 2
  mustHold "p5_liveStopDepth" liveStopDepthOk

#guard
  -- 5. Proposal reversal inside nested `runUntilIdleOrPrompt 2` across checkpoint event
  --    truncation (`g.events.size < preStepEvIdx`):
  --    (a) `shouldDrain == true` via `.finishBecomeCast` whose spell left the stack:
  --        `reverseProposedSpell?` must drain only to `activeStopDepth` (shifted `2 -> 3`
  --        by `ensureControlOwner`) and leave `[receivePriority, A, B]` intact;
  --    (b) `shouldDrain == false` with a pre-proposal open prompt (`Pending.chooseX`):
  --        checkpoint truncation + `ensureControlOwner` still shifts `activeStopDepth`
  --        from `2` to `3` so clearing the prompt and resuming never pops `B`.
  let gPropBase := insertObject gAB bear p0 (.hand p0)
  let propBearObj := gPropBase.object! (gPropBase.player p0).hand.back!
  let missingProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 2
    spellId := ⟨99999⟩
    original := propBearObj
  }
  let gRevDrain0 :=
    ((((gPropBase.pushProposalScope p0 (.spell false)).change (.proposedSpell (some missingProp))).logMsg
      "speculative-1").logMsg "speculative-2").pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gRevDrain := gRevDrain0.runUntilIdleOrPrompt 2
  let gRevOpenBase := gPropBase.change (.pending (.chooseX p0))
  let gRevOpen0 :=
    ((((gRevOpenBase.pushProposalScope p0 (.spell false)).changes
      #[.pending .none, .proposedSpell (some missingProp)]).logMsg
      "speculative-open-1").logMsg "speculative-open-2")
  let gRevOpenMid := (gRevOpen0.pushStopDepth 2).reverseProposedSpell (resumeContinuation := true)
  let revOpenMidStop := gRevOpenMid.activeStopDepth
  let gRevOpenResumed :=
    ((gRevOpenMid.change (.pending .none)).runUntilIdleOrPrompt gRevOpenMid.activeStopDepth).popStopDepth
  let gRevOpenViaLoop :=
    (gRevOpen0.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))).runUntilIdleOrPrompt 2
  let revTruncAndNestedDrainOk :=
    gRevDrain.events.size < gRevDrain0.events.size &&
    gRevDrain.proposedSpell.isNone &&
    gRevDrain.pending == .none &&
    gRevDrain.tasks == expectedAB &&
    gRevDrain.taskStopDepths.isEmpty &&
    !gRevDrain.log.contains "outer-B" &&
    !gRevDrain.log.contains "outer-A" &&
    gRevOpenMid.events.size < gRevOpen0.events.size &&
    gRevOpenMid.pending == .chooseX p0 &&
    revOpenMidStop == 3 &&
    gRevOpenResumed.tasks == expectedAB &&
    gRevOpenResumed.taskStopDepths.isEmpty &&
    !gRevOpenResumed.log.contains "outer-B" &&
    !gRevOpenResumed.log.contains "outer-A" &&
    gRevOpenViaLoop.pending == .chooseX p0 &&
    gRevOpenViaLoop.tasks == expectedAB &&
    gRevOpenViaLoop.taskStopDepths.isEmpty &&
    !gRevOpenViaLoop.log.contains "outer-B"
  mustHold "p5_revTruncAndNestedDrain" revTruncAndNestedDrainOk &&
  mustHold "p5.replay"
    (replayOk #[gRevDrain]) &&
  mustHold "p5.replay"
    (replayOk #[gRevOpenResumed]) &&
  mustHold "p5.replay"
    (replayOk #[gRevOpenViaLoop])

end Part28aG5


end Phase5StopDepthRegression

/-!
## Phase 6 — CR 800.4 `collectPlayersChoice` leave-the-game regressions

Verify that `Core.deliverInterpDecline` preserves a lone `collectPlayersChoice`
frame when `ctx.controller` (who is currently being prompted) leaves the game:
later living players are still prompted and previously chosen creatures / wheel
accepts are still carried out (CR 800.4 only skips the player who left).
-/
section Phase6CollectPlayersLeaveRegression

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3 := miniThreePlayer

  -- 1. `Effect.triggerEachPlayerSacrificesCreature` across `#[p0, p1, p2]` where `p0` (`ctx.controller` & `cur`) concedes:
  --    `p0` is skipped, `p1` is prompted next, then `p2`, and both `p1`'s and `p2`'s creatures are sacrificed.
  let gSac0 :=
    addPermanent (addPermanent (addPermanent g3 bear p0 p0) bear p1 p1) bear p2 p2
  let b1 := (gSac0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let b2 := (gSac0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacAsk := gSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gSacP0Left := mustApply gSacAsk p0 .concede
  let gSacP1Chose := mustApply gSacP0Left p1 (.sacrifice b1)
  let gSacDone := mustApply gSacP1Chose p2 (.sacrifice b2)
  let beginSacAdvanceOk :=
    (match gSacP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    (match gSacP1Chose.pending with | .resolutionChoice q (.chooseObjects ..) => q == p2 | _ => false) &&
    gSacDone.pending == .none &&
    (gSacDone.findObject? b1).isNone &&
    (gSacDone.findObject? b2).isNone

  -- 2. Lone `collectPlayersChoice (.sacrificeCreatures ..)` where `p2` already chose `b2`
  --    and `p0` (`ctx.controller` & `cur`, `rest = #[]`) concedes: `b2` must still be sacrificed!
  let gSacPaid0 :=
    addPermanent (addPermanent g3 bear p0 p0) bear p2 p2
  let spB0 := (gSacPaid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let spB2 := (gSacPaid0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacPaidAsk :=
    (gSacPaid0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p0) #[] #[(p2, #[spB2])]]
    })).beginResolutionChoice p0
      (.chooseObjects {
        candidates := #[spB0]
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield
      })
      "must sacrifice a creature"
  let gSacPaidDone := mustApply gSacPaidAsk p0 .concede
  let storedSacPaidOk :=
    gSacPaidDone.pending == .none &&
    (gSacPaidDone.findObject? spB2).isNone &&
    (gSacPaidDone.player p2).graveyard.any (fun id => (gSacPaidDone.object! id).name == bear.name)

  -- 3. Lone `collectPlayersChoice (.mayWheel 2)` where `p2` already accepted, `p0` (`ctx.controller` & `cur`)
  --    concedes, and `p1` is in `rest`: `p1` is prompted next, and after `p1` declines `p2` still wheels!
  let gWh0 := insertObject g3 bear p2 (.hand p2)
  let p2HandBefore := (gWh0.player p2).hand.size
  let p1HandBefore := (gWh0.player p1).hand.size
  let gWhAsk :=
    (gWh0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.mayWheel 2) (some p0) #[p1] #[(p2, #[])]]
    })).beginResolutionChoice p0
      (.chooseBool "may discard your hand and draw 2 cards (accept), or decline" (defaultAns := .decline))
      "may wheel"
  let gWhP0Left := mustApply gWhAsk p0 .concede
  let gWhDone := mustApply gWhP0Left p1 .decline
  let wheelResumeOk :=
    (match gWhP0Left.pending with | .resolutionChoice q (.chooseBool ..) => q == p1 | _ => false) &&
    gWhDone.pending == .none &&
    (gWhDone.player p1).hand.size == p1HandBefore &&
    (gWhDone.player p2).hand.size == 2 &&
    (gWhDone.player p2).graveyard.size == p2HandBefore

  -- 4. `Effect.deathDeathtouchOppSac` across opponents `#[p0, p1]` where `p0` concedes:
  --    `p1` is prompted for their nontoken creature and sacrifices it.
  let gNt0 := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1
  let ntB1 := (gNt0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gNtAsk := gNt0.applyEffect p2 Effect.deathDeathtouchOppSac #[]
  let gNtP0Left := mustApply gNtAsk p0 .concede
  let gNtDone := mustApply gNtP0Left p1 (.sacrifice ntB1)
  let nontokenAdvanceOk :=
    (match gNtP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    gNtDone.pending == .none &&
    (gNtDone.findObject? ntB1).isNone

  mustHold "p6_beginSacAdvance" beginSacAdvanceOk &&
  mustHold "p6_storedSacPaid" storedSacPaidOk &&
  mustHold "p6_wheelResume" wheelResumeOk &&
  mustHold "p6_nontokenAdvance" nontokenAdvanceOk &&
  mustHold "p6.replay" (replayOk #[gSacP0Left, gSacDone, gSacPaidDone, gWhP0Left, gWhDone, gNtP0Left, gNtDone])

end Phase6CollectPlayersLeaveRegression

/-!
## Phase 6 — PR #742 review regressions

1. `afterDiscoverCast` lifted above `bindClose` in both `.player` dispatch
   (`pushAboveBind`) and `.afterDiscoverLoop` resume (`pushAbove`), so a `.bind`
   body always sees the declined discovered card in hand and missed cards on the
   library bottom (not still in exile).
2. `Core.deliverStepOutcomeToInterp?` merges overrides via
   `mergeStepOutcomeOverride` and walks past non-`bindClose` frames (e.g.
   `.seqRest`) to the enclosing `.bindClose`, preserving tracked `excessDamage`
   alongside a later color/subtype/parity/player choice in the same bound step.
3. `shiftInstrTargetSlots` shifts all remaining target-bearing subfields on later
   chosen modes (`TriggeredAbility.pattern`, `DelayedTriggerSpec.pattern`,
   `MoveChoiceSpec.groupConstraint?`, `SearchLibrarySpec.groupConstraint?`,
   `PlayerOp.addMana`, `MoveMods.enterKeywords`, `EnterMods.grantKeywordsUntilEot`,
   `ContinuousModification.grant*`, `CustomTokenSpec`, `EmblemSpec`,
   `ResolutionChoiceKind.keyword`) while keeping a granted/reflexive/delayed
   ability's own target slots unshifted.
-/
section Phase6ReviewRegressions

namespace Part28aG7

private def p0 : PlayerId := ⟨0⟩

private def gBase := emptyHand miniAfterDraw p0

-- 3. `shiftInstrTargetSlots` completeness + own-target preservation (direct AST + end-to-end 2-mode spell).
private def diePat0 : TriggerPattern := .zoneChange (.sameAs (.target 0)) .battlefield .graveyard none none

private def diePat1 : TriggerPattern := .zoneChange (.sameAs (.target 1)) .battlefield .graveyard none none

private def creTargetSlot : TargetSlot := { domain := .object .battlefield (.hasType .creature) }

private def targetedPingAb : ActivatedAbility := {
  cost := CostSpec.tapOnly
  effect := {
    targets := TargetSpec.single creTargetSlot
    body := .damage (.deal .this (.targetSlot 0) (.const 1))
  }
  costReductions := #[{ amount := .const 1, condition? := some (.forAll (.target 0) (.hasType .creature)) }]
}

#guard
  -- 1. `.afterDiscoverCast` runs BEFORE `.bindClose` on both direct hit and `.afterDiscoverLoop` resume.
  let highMvDef : CardDef := creature "P6Big" (ManaCost.ofGeneric 5) #[.beast] 5 5
  let lowHitDef : CardDef := creature "P6Small" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let discoverBindBody : Instruction :=
    .seq #[
      .life (.gain .you (.playerMetric .handSize .you)),
      .ifCond (.not (.exists (.inZones .exile .anyObject)))
        (.life (.gain .you (.const 10)))
        .noop
    ]
  -- 1a. Direct `.player (.discover ..)` hit path (`pushAboveBind`):
  --     clear library, push hit then miss (so miss is on top, hit is second).
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gDisc0 :=
    insertObject (insertObject (clearLib gBase p0) lowHitDef p0 (.library p0)) highMvDef p0 (.library p0)
  let lifeBeforeDirect := (gDisc0.player p0).life
  let gDiscAsk :=
    gDisc0.runInstruction { controller := p0 }
      (.bind ⟨0⟩ (.player (.discover .you (.const 3))) discoverBindBody)
  let exiledObjs (g : Game) : Array GameObject := g.objects.filter (·.zone == .exile)
  let gDiscDone := mustApply gDiscAsk p0 .decline
  let discoverDirectOk :=
    (match gDiscAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscDone.pending == .none &&
    (gDiscDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscDone).isEmpty &&
    (gDiscDone.player p0).library.size == 1 &&
    (gDiscDone.player p0).life == lifeBeforeDirect + 11
  -- 1b. Paused `.afterDiscoverLoop` resume path (`pushAbove`):
  --     miss already in exile, hit on top of library, `.afterDiscoverLoop` sitting directly above `.bindClose`.
  let gDiscLoop0 :=
    insertObject (insertObject (clearLib gBase p0) highMvDef p0 .exile) lowHitDef p0 (.library p0)
  let missExileId := (exiledObjs gDiscLoop0).back!.id
  let lifeBeforeLoop := (gDiscLoop0.player p0).life
  let gDiscLoopAsk :=
    (gDiscLoop0.pushTask (.interp {
      ctx := { controller := p0, oneShotEffectId := ⟨1⟩ }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gDiscLoop0.events.size ⟨1⟩ discoverBindBody none,
        .afterDiscoverLoop p0 3 #[missExileId] testCause none
      ]
    })).runUntilIdleOrPrompt 0
  let gDiscLoopDone := mustApply gDiscLoopAsk p0 .decline
  let discoverLoopResumeOk :=
    (match gDiscLoopAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscLoopDone.pending == .none &&
    (gDiscLoopDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscLoopDone).isEmpty &&
    (gDiscLoopDone.player p0).library.size == 1 &&
    (gDiscLoopDone.player p0).life == lifeBeforeLoop + 11
  mustHold "p6r_discoverDirect" discoverDirectOk &&
  mustHold "p6r.replay" (replayOk #[gDiscAsk]) &&
  mustHold "p6r.replay" (replayOk #[gDiscDone]) &&
  mustHold "p6r_discoverLoopResume" discoverLoopResumeOk &&
  mustHold "p6r.replay" (replayOk #[gDiscLoopAsk]) &&
  mustHold "p6r.replay" (replayOk #[gDiscLoopDone])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2. `Core.deliverStepOutcomeToInterp?` walks past `.seqRest` to enclosing `.bindClose` and merges overrides.
  let blueWallDef : CardDef := creature "P6BlueWall" (ManaCost.ofColor .blue) #[.wall] 0 4
  let gOv0 := addPermanent (addPermanent gBase bear p1 p1) blueWallDef p0 p0
  let targetBearId := (gOv0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let srcWallId := (gOv0.permanentsOf p0).find? (·.name == blueWallDef.name) |>.get!.id
  let lifeBeforeOv := (gOv0.player p0).life
  let excessAndColorInstr : Instruction :=
    .bind ⟨0⟩
      (.seq #[
        .seq #[
          .damage (.deal .this (.objects (.target 0)) (.const 5) { trackExcess := true }),
          .player (.choose .you .color)
        ],
        .life (.gain .you (.const 1))
      ])
      (.seq #[
        .life (.gain .you (.stepMetric .excessDamage ⟨0⟩)),
        .ifCond (.exists (.inZones .battlefield (.hasColor (.fromStep ⟨0⟩))))
          (.life (.gain .you (.const 10)))
          .noop
      ])
  let gOvAsk :=
    gOv0.runInstruction
      { controller := p0, sourceId := some srcWallId, targets := #[.permanent targetBearId],
        targetSlots := #[#[.permanent targetBearId]] }
      excessAndColorInstr
  let topIsSeqRest :=
    match gOvAsk.topInterp? with
    | some st =>
      (match st.stack.back? with | some (.seqRest ..) => true | _ => false) &&
      st.stack.any fun | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 3 | _ => false
    | none => false
  -- Choose blue (mode 1): must walk past `.seqRest`, merge `chosenColor? := some .blue` with `excessDamage := 3`,
  -- run `+1` from `.seqRest`, then `+3` (excess) and `+10` (blue permanent matches chosen color) = `+14` life!
  let gOvDone := mustApply gOvAsk p0 (.chooseMode 1)
  -- Also verify `.parity`, `.subtype`, and `.player` merge with a pre-existing `excessDamage` override under `.seqRest`.
  let gMergeDirect0 :=
    gOv0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gOv0.events.size ⟨1⟩ .noop (some { excessDamage := 4 }),
        .seqRest #[.noop] 0 false
      ]
    })
  let mergedParityOk :=
    match gMergeDirect0.deliverStepOutcomeToInterp? { chosenParity? := some true, succeeded := true } with
    | some g1 =>
      match g1.topInterp? with
      | some st =>
        st.stack.any fun
          | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 4 && ov.chosenParity? == some true && ov.succeeded
          | _ => false
      | none => false
    | none => false
  let deliverMergeOk :=
    (match gOvAsk.pending with | .resolutionChoice q (.chooseOption (.color 0 none _ _)) => q == p0 | _ => false) &&
    topIsSeqRest &&
    gOvDone.pending == .none &&
    (gOvDone.player p0).life == lifeBeforeOv + 14 &&
    mergedParityOk
  mustHold "p6r_deliverMerge" deliverMergeOk &&
  mustHold "p6r.replay" (replayOk #[gOvAsk]) &&
  mustHold "p6r.replay" (replayOk #[gOvDone])

#guard
  let shiftAstCoreOk :=
    -- (a) `TriggeredAbility.pattern` + targeted vs untargeted body + reflexive `xBound?`:
    (match shiftInstrTargetSlots 1 (.queueReflexiveTrigger {
        word := .when, pattern := diePat0
        effect := {
          targets := { slots := #[{
            domain := .object .battlefield (.hasType .creature)
            count := .upToX
            xBound? := some (.objectStat .power (.target 0))
          }] }
          body := .damage (.deal .this (.targetSlot 0) (.const 1))
        }
      }) with
      | .queueReflexiveTrigger ab =>
        ab.pattern == diePat1 &&
        ab.effect.targets.slots[0]?.bind (·.xBound?) == some (.objectStat .power (.target 1)) &&
        ab.effect.body == .damage (.deal .this (.targetSlot 0) (.const 1))
      | _ => false) &&
    -- (b) `DelayedTriggerSpec.pattern` + untargeted body shifted, targeted body preserved:
    (match shiftInstrTargetSlots 1 (.installEffect (.createDelayedTrigger {
        pattern := diePat0
        effect := { body := .moveZone (.target 0) .exile .exile {} }
      })) with
      | .installEffect (.createDelayedTrigger dt) =>
        dt.pattern == diePat1 && dt.effect.body == .moveZone (.target 1) .exile .exile {}
      | _ => false) &&
    -- (c) `MoveChoiceSpec.groupConstraint?` and `SearchLibrarySpec.groupConstraint?`:
    (match shiftInstrTargetSlots 1 (.moveZone (.inZones .yourGraveyard .anyObject) (.battlefield (.player .you)) .put
        { choice? := some { groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0))) } }) with
      | .moveZone _ _ _ mods =>
        mods.choice?.bind (·.groupConstraint?) == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.player (.searchLibrary {
        groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0)))
      })) with
      | .player (.searchLibrary sp) =>
        sp.groupConstraint? == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    -- (d) `PlayerOp.addMana` `ManaProductionSpec`:
    (match shiftInstrTargetSlots 1 (.player (.addMana .you {
        spec := .sequence #[(.colored .green, .objectStat .power (.target 0))]
      })) with
      | .player (.addMana _ ms) =>
        ms.spec == .sequence #[(.colored .green, .objectStat .power (.target 1))]
      | _ => false) &&
    -- (e) `MoveMods.enterKeywords` & `EnterMods.grantKeywordsUntilEot`:
    (match shiftInstrTargetSlots 1 (.moveZone (.target 0) (.battlefield (.player .you)) .put
        { enterKeywords := #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 0))])] }) with
      | .moveZone _ _ _ mods =>
        mods.enterKeywords == #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 1))])]
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.create (.tokens .you (.const 1) (.predefined .treasure)
        { grantKeywordsUntilEot := #[.landwalk (.sameAs (.target 0))] })) with
      | .create (.tokens _ _ _ em) =>
        em.grantKeywordsUntilEot == #[.landwalk (.sameAs (.target 1))]
      | _ => false)
  mustHold "p6r_shiftAstCore" shiftAstCoreOk

#guard
  let untargetedGainAb : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let targetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := {
      targets := TargetSpec.single creTargetSlot
      body := .damage (.deal .this (.targetSlot 0) (.const 2))
    }
  }
  let untargetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let shiftAstGrantsOk :=
    -- (f) `ContinuousModification.grantActivated` / `grantTriggered` / `grantStatic` / `grantKeywords`,
    --     preserving own `.target 0` on targeted granted abilities while shifting outer references:
    (match shiftInstrTargetSlots 1 (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
        (.all #[
          .grantActivated #[targetedPingAb, untargetedGainAb],
          .grantTriggered #[targetedTrigAb, untargetedTrigAb],
          .grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs (.target 0) }
            (.modifyPT (.const 1) (.const 1))],
          .grantKeywords #[.protection (.quality (.sameAs (.target 0)))]
        ]))) with
      | .installEffect (.applyContinuous _ (.target 1) (.all #[
          .grantActivated #[a1, a2],
          .grantTriggered #[t1, t2],
          .grantStatic #[.continuous none sc _],
          .grantKeywords #[.protection (.quality (.sameAs (.target 1)))]
        ])) =>
        a1 == targetedPingAb &&
        a2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        t1.pattern == diePat1 && t1.effect.body == targetedTrigAb.effect.body &&
        t2.pattern == diePat1 && t2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        sc.pred == .sameAs (.target 1)
      | _ => false) &&
    -- (g) `CustomTokenSpec` & `EmblemSpec`:
    (match shiftInstrTargetSlots 1 (.create (.emblem .you {
        triggeredAbilities := #[targetedTrigAb]
        activatedAbilities := #[targetedPingAb, untargetedGainAb]
      })) with
      | .create (.emblem _ emb) =>
        emb.triggeredAbilities[0]?.map (·.pattern) == some diePat1 &&
        emb.triggeredAbilities[0]?.map (·.effect.body) == some targetedTrigAb.effect.body &&
        emb.activatedAbilities[0]? == some targetedPingAb &&
        emb.activatedAbilities[1]?.map (·.effect.body) ==
          some (.life (.gain .you (.objectStat .power (.target 1))))
      | _ => false)
  mustHold "p6r_shiftAstGrants" shiftAstGrantsOk

#guard
  -- End-to-end 2-mode spell resolution (`chosenModes := #[0, 1]`):
  -- Mode 1 targets `creA` (1/1, slot 0); Mode 2 targets `creB` (4/4, shifted to slot 1).
  let creADef : CardDef := creature "P6OneOne" ManaCost.empty #[.elf] 1 1
  let creBDef : CardDef := creature "P6FourFour" ManaCost.empty #[.beast] 4 4
  let gMod0 := addPermanent (addPermanent gBase creADef p0 p0) creBDef p0 p0
  let creAId := (gMod0.permanentsOf p0).find? (·.name == creADef.name) |>.get!.id
  let creBId := (gMod0.permanentsOf p0).find? (·.name == creBDef.name) |>.get!.id
  let modalInstr : Instruction :=
    .chooseModes {
      minModes := .const 2, maxModes := .const 2
      modes := #[
        { targets := TargetSpec.single creTargetSlot
          body := .permanent (.setTapped (.target 0) true) },
        { targets := TargetSpec.single creTargetSlot
          body := .seq #[
            .player (.addMana .you { spec := .sequence #[(.colored .green, .objectStat .power (.target 0))] }),
            .installEffect (.createDelayedTrigger {
              pattern := diePat0
              effect := Effect.gainLife 1
            }),
            .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.grantActivated #[targetedPingAb]))
          ] }
      ]
    }
  let gModRes :=
    ((gMod0.change (.pushContinuationFrame { resolvingModes := some #[0, 1] })).runInstruction
      { controller := p0, targets := #[.permanent creAId, .permanent creBId] }
      modalInstr).change .popContinuationFrame
  let greenPool := ((gModRes.player p0).manaPool.units.filter (·.mana == .colored .green)).size
  let delayedPatShifted :=
    gModRes.delayedTriggers.any fun dt =>
      match dt.kind with
      | .generic pat .. => pat == diePat1
      | _ => false
  let creBGainedPing :=
    (gModRes.activatedAbilitiesOf (gModRes.object! creBId)).any (·.effect.body == targetedPingAb.effect.body)
  let creADidNotGainPing :=
    !(gModRes.activatedAbilitiesOf (gModRes.object! creAId)).any (·.effect.body == targetedPingAb.effect.body)
  let modalEndToEndOk :=
    (gModRes.object! creAId).status.tapped &&
    !(gModRes.object! creBId).status.tapped &&
    greenPool == 4 &&
    delayedPatShifted &&
    creBGainedPing &&
    creADidNotGainPing
  mustHold "p6r_modalEndToEnd" modalEndToEndOk &&
  mustHold "p6r.replay" (replayOk #[gModRes])

end Part28aG7


end Phase6ReviewRegressions

/-! ### Phase 7 Regressions: single Layer-3 application invariant across non-idempotent
chained text changes, authoritative `evalLayer6Aux` CR 613.8 dependency + CR 613.7c
keyword-counter timestamp ordering, `replaceTokenBatchesChoice` `.replaceTokens`
`CustomTokenSpec.abilities` preservation and `.extraTokenWith` non-Treasure /
`extraCount > 1` / non-Food `triggerPred`, and error-returning `declareAttackers` /
`declareBlockers` without panics -/
section Phase7Regressions

namespace Part28aG8

private def p0 : PlayerId := ⟨0⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 7 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

-- 3. `replaceTokenBatchesChoice` fixes:
--    (a) `.replaceTokens` preserves `CustomTokenSpec.abilities`
--    (b) `.extraTokenWith` honors non-Treasure token spec, `extraCount > 1`, and non-Food `triggerPred`
private def tapGainLifeAb : ActivatedAbility := {
  cost := CostSpec.ofItems #[.tapSelf]
  effect := Effect.gainLife 1
}

private def repTokPermDef : CardDef := {
  name := "P7 Token Replacer"
  types := #[.enchantment]
  staticAbilities := #[
    .replacement none (.replaceTokens .you (.hasSubtype (.literal .goblin)) (.custom {
      types := #[.creature], subtypes := #[.dragon], colors := ColorSet.singleton .red,
      power? := some (.const 2), toughness? := some (.const 2),
      abilities := #[.activated tapGainLifeAb]
    })),
    .replacement none (.extraTokenWith .you (.hasSubtype (.literal .elf)) (.predefined .clue) 2)
  ]
}

private def gTok0 := addPermanent miniAfterDraw repTokPermDef p0 p0

#guard
  -- 1. Non-idempotent chained Layer-3 text changes (`#[Goblin→Bear, Elf→Goblin]`):
  --    Under a single Layer-3 application, `Elf` becomes `Goblin` (NOT `Bear`!).
  --    Double-applying Layer 3 in `triggerModesOf`, `targetSpecOf`, or `resolveTop`
  --    would turn `Elf` → `Goblin` → `Bear`.
  let mode0ElfPump : Effect := {
    targets := .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])) (.exact 1)
    body := .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let mode1ElfToken : Effect := {
    body := .create (.tokens .you (.const 1) (.custom {
      types := #[.creature], subtypes := #[.elf], colors := ColorSet.singleton .green,
      power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
    }))
  }
  let l3ModalDef : CardDef := {
    bear with
    name := "P7 L3 Modal Source"
    subtypes := #[.wizard]
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisEnters #[mode0ElfPump, mode1ElfToken]
    ]
  }
  let goblinDef : CardDef := creature "P7 Goblin" ManaCost.empty #[.goblin] 1 1
  let gL3Base :=
    addPermanent (addPermanent (insertObject miniAfterDraw l3ModalDef p0 (.hand p0)) goblinDef p0 p0) bear p0 p0
  let srcHandId := (gL3Base.player p0).hand.back!
  let gobId := (gL3Base.permanentsOf p0).find? (·.name == goblinDef.name) |>.get!.id
  let bearId := (gL3Base.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Install Goblin→Bear FIRST (earlier timestamp), then Elf→Goblin SECOND (later timestamp):
  let gL3Setup :=
    (gL3Base.createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .goblin .bear)) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .elf .goblin)) .indefinite)
      (cause := some testCause)
  let (gL3Put, srcPermId) := gL3Setup.putOntoBattlefield srcHandId p0 (cause := some testCause)
  let srcPerm := gL3Put.object! srcPermId
  -- (a) `triggeredAbilities` applies the chain ONCE: Elf → Goblin (not Bear).
  let trigAbL3 := (gL3Put.triggeredAbilities srcPerm)[0]!
  let abModesOk :=
    match trigAbL3.effect.body with
    | .chooseModes ms =>
      ms.modes[0]!.targets ==
        .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
      ms.modes[1]!.body == .create (.tokens .you (.const 1) (.custom {
        types := #[.creature], subtypes := #[.goblin], colors := ColorSet.singleton .green,
        power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
      }))
    | _ => false
  -- (b) Put trigger on stack and verify `triggerModesOf` + `targetSpecOf` + legal targets:
  let gL3Trig := gL3Put.receivePriority p0
  let trigStackId := gL3Trig.stack[0]!.objectId
  let trigStackObj := gL3Trig.object! trigStackId
  let stackedModes := gL3Trig.triggerModesOf trigStackObj
  let triggerModesOnceOk :=
    stackedModes.size == 2 &&
    stackedModes[0]!.targetSpec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1)
  let gL3Mode0 := mustApply gL3Trig p0 (.chooseMode 0)
  let mode0Obj := gL3Mode0.object! trigStackId
  let mode0Spec := gL3Mode0.targetSpecOf mode0Obj
  let mode0Legal := gL3Mode0.legalTargetsForSpec p0 mode0Spec (some srcPermId) (stackSelfId := some trigStackId)
  let targetSpecOnceOk :=
    mode0Spec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
    mode0Legal.contains (.permanent gobId) &&
    !mode0Legal.contains (.permanent bearId)
  -- (c) Choose mode 1 and resolve via `resolveTop`: creates a Goblin token (NOT Bear)!
  let gL3Mode1 := mustApply gL3Trig p0 (.chooseMode 1)
  let gL3Res := gL3Mode1.resolveTop
  let createdGobTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .goblin && !gL3Res.hasSubtype o .bear
  let createdBearTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .bear
  let layer3OnceOk := abModesOk && triggerModesOnceOk && targetSpecOnceOk && createdGobTok && !createdBearTok
  mustHold "p7_layer3Once" layer3OnceOk &&
  mustHold "p7.replay" (replayOk #[gL3Mode0]) &&
  mustHold "p7.replay" (replayOk #[gL3Res])

#guard
  -- 2. Authoritative `evalLayer6Aux`: CR 613.7c keyword-counter timestamp ordering + CR 613.8 dependency.
  let gL6a0 := addPermanent miniAfterDraw bear p0 p0
  let cId := (gL6a0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Flying counter (T1) -> lose all abilities (T2 > T1) -> trample counter (T3 > T2):
  let gL6a1 := gL6a0.recordPutCounters cId .flying 1 (some p0) (cause := some testCause)
  let gL6a2 := gL6a1.createEffect (.layered (.objects #[cId]) (.abilities {} .all) .indefinite) (cause := some testCause)
  let gL6a3 := gL6a2.recordPutCounters cId .trample 1 (some p0) (cause := some testCause)
  let cObjA := gL6a3.object! cId
  let snapA := gL6a3.snapshot cObjA
  let l6CounterTsOk :=
    !gL6a3.hasFlying cObjA &&
    gL6a3.hasTrample cObjA &&
    !snapA.keywords.contains Keyword.flying &&
    snapA.keywords.contains Keyword.trample
  -- CR 613.8 dependency: (T1) creatures without flying gain lifelink; (T2 > T1) gains flying.
  -- T1 depends on T2, so T2 applies first and T1 does NOT grant lifelink:
  let gL6b1 := gL6a0.createEffect
    (.layered (.creaturesWithout #[Keyword.flying]) (.abilities { keywords := #[Keyword.lifelink] } .none) .indefinite)
    (cause := some testCause)
  let gL6b2 := gL6b1.createEffect
    (.layered (.objects #[cId]) (.abilities { keywords := #[Keyword.flying] } .none) .indefinite)
    (cause := some testCause)
  let cObjB := gL6b2.object! cId
  let snapB := gL6b2.snapshot cObjB
  let l6DepOk :=
    gL6b2.hasFlying cObjB &&
    !gL6b2.hasLifelink cObjB &&
    snapB.keywords.contains Keyword.flying &&
    !snapB.keywords.contains Keyword.lifelink
  let (gTok1, _) := gTok0.createToken p0
    { name := "Goblin", types := #[.creature], subtypes := #[.goblin], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let dragonTok? := (gTok1.permanentsOf p0).find? fun o => o.printed.isToken && gTok1.hasSubtype o .dragon
  let replacePreservesAbOk :=
    match dragonTok? with
    | some dt => (gTok1.activatedAbilitiesOf dt).any (·.effect.body == tapGainLifeAb.effect.body)
    | none => false
  mustHold "p7_l6CounterTs" l6CounterTsOk &&
  mustHold "p7.replay" (replayOk #[gL6a3]) &&
  mustHold "p7_l6Dep" l6DepOk &&
  mustHold "p7.replay" (replayOk #[gL6b2]) &&
  mustHold "p7_replacePreservesAb" replacePreservesAbOk &&
  mustHold "p7.replay" (replayOk #[gTok1])

#guard
  let p1 : PlayerId := ⟨1⟩
  let (gTok2, _) := gTok0.createToken p0
    { name := "Elf", types := #[.creature], subtypes := #[.elf], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let elfCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .elf).size
  let clueCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .clue).size
  let treasCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .treasure).size
  let (gTok3, _) := gTok0.createToken p0
    { name := "Bear", types := #[.creature], subtypes := #[.bear], isToken := true,
      power := some (.fixed 2), toughness := some (.fixed 2) } (cause := some testCause)
  let nonMatchClueCnt := ((gTok3.permanentsOf p0).filter fun o => o.printed.isToken && gTok3.hasSubtype o .clue).size
  let extraTokOk := elfCnt == 1 && clueCnt == 2 && treasCnt == 0 && nonMatchClueCnt == 0
  -- 4. `declareAttackers` / `declareBlockers` return `.error` (no panic) on nonexistent or duplicate IDs.
  let hasteBearDef : CardDef := { bear with name := "P7 Haste Bear", keywords := #[Keyword.haste] }
  let gComb0 := addPermanent (addPermanent miniAfterDraw hasteBearDef p0 p0) hero p1 p1
  let atkId := ((gComb0.permanentsOf p0).find? (fun (o : GameObject) => o.name == hasteBearDef.name)).get!.id
  let blkId := ((gComb0.permanentsOf p1).find? (fun (o : GameObject) => o.name == hero.name)).get!.id
  let gCombReady := skipToPending gComb0 .declareAttackers 40
  let missingAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[⟨999999⟩]) with
    | .error _ => true
    | .ok _ => false
  let dupAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[atkId, atkId]) with
    | .error _ => true
    | .ok _ => false
  let gBlkPrompt := skipToPending (mustApply gCombReady p0 (.declareAttackers #[atkId])) .declareBlockers 20
  let missingBlkErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(⟨999999⟩, atkId)]) with
    | .error _ => true
    | .ok _ => false
  let missingBlkTargetErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(blkId, ⟨999999⟩)]) with
    | .error _ => true
    | .ok _ => false
  mustHold "p7_extraTok" extraTokOk &&
  mustHold "p7.replay" (replayOk #[gTok2]) &&
  mustHold "p7.replay" (replayOk #[gTok3]) &&
  mustHold "p7_combatValidation" missingAtkErr &&
  mustHold "p7_combatValidation" dupAtkErr &&
  mustHold "p7_combatValidation" missingBlkErr &&
  mustHold "p7.replay" (replayOk #[gBlkPrompt]) &&
  mustHold "p7_combatValidation" missingBlkTargetErr

end Part28aG8


end Phase7Regressions

/-! ### Phase 8 Regressions: `ProposedSpell.effectiveFaceAndCost` & repeatable alt costs,
`AlternativeCastChoice` separation (Morph/Impending vs Kicker), `beamMeUpCreature` reservation,
`CostPick.isBfSacRemoval` on `.removeCounters` vs `.sacrifice`, Crew `effectiveCrewPower`
multiplier & negative-power clamping in `Agent` / `ManaSolver`, non-greedy `solveTwobridsPay`,
and `ManaSolver` flow planner / binary-searched `maxAffordableX` / exact `O(|P|)` forced-source
probing on >20 sources -/
section Phase8Regressions

namespace Part28aG9

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 3. `beamMeUpCreature` battlefield-removal reservation & `CostPick.isBfSacRemoval`
--    (`.removeCounters` allowed, self-sacrifice & altar-sacrifice blocked, plain `{T}` allowed):
private def elfDorkDef : CardDef := {
  creature "P8 ElfDork" (ManaCost.ofColor .green) #[.elf] 1 1 with
  keywords := #[Keyword.haste]
  activatedAbilities := #[
    ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)]),
    { cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .red, .const 1)] } } }
  ]
}

#guard
  -- 1. `applyRepeatableCostToProposed` preserves Sneak & Beam Me Up alt costs (`effectiveFaceAndCost`):
  let sneakSquadDef : CardDef := {
    creature "P8 SneakSquad" (ManaCost.ofGeneric 5) #[.ninja] 3 3 with
    keywords := #[.sneak (CostSpec.ofGeneric 1), .squad (CostSpec.ofGeneric 2)]
  }
  let hasteBearDef : CardDef := { bear with name := "P8 UnblockedAtk", keywords := #[Keyword.haste] }
  let gSn0 := insertObject (addPermanent g0 hasteBearDef p0 p0) sneakSquadDef p0 (.hand p0)
  let snAtkId := (gSn0.permanentsOf p0).find? (·.name == hasteBearDef.name) |>.get!.id
  let snCardId := (gSn0.player p0).hand.back!
  let gSnStep1 := skipToPending gSn0 .declareAttackers 40
  let gSnStep2 := skipToPending (mustApply gSnStep1 p0 (.declareAttackers #[snAtkId])) .declareBlockers 20
  let gSnNoBlk := mustApply gSnStep2 ⟨1⟩ (.declareBlockers #[])
  let gSnProp := mustApply gSnNoBlk p0 (.castWithSneak snCardId snAtkId)
  let gSnSquad1 := mustApply gSnProp p0 (.announceRepeatableCost 1)
  let bmuRepDef : CardDef := {
    name := "P8 BmuReplicate", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .replicate (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gBr0 := addPermanent (insertObject g0 bmuRepDef p0 (.graveyard p0)) bear p0 p0
  let brBearId := (gBr0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let brCardId := (gBr0.player p0).graveyard.back!
  let gBrProp := mustApply gBr0 p0 (.castWithBeamMeUp brCardId brBearId)
  let gBrRep1 := mustApply gBrProp p0 (.announceRepeatableCost 1)
  let altRepeatableOk :=
    gSnProp.pending == .chooseRepeatableCost p0 .squad &&
    gSnSquad1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesSquad == 1) &&
    gBrProp.pending == .chooseRepeatableCost p0 .replicate &&
    gBrRep1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesReplicate == 1)
  -- 2. `AlternativeCastChoice` separation (Impending + Kicker on the same card; `prop.kicked` stays false):
  let impKickDef : CardDef := {
    creature "P8 ImpKick" (ManaCost.ofGeneric 5) #[.avatar] 4 4 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 3 (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
  }
  let gIk0 := (insertObject g0 impKickDef p0 (.hand p0)).record
    (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let ikCardId := (gIk0.player p0).hand.back!
  let ikPriOk := gIk0.hasGameStatePriorityAction p0
  let gIkProp := mustApply gIk0 p0 (.cast ikCardId)
  let gIkImp := mustApply gIkProp p0 (.announceAlternativeCast true)
  let gIkDeclImp := mustApply gIkProp p0 (.announceAlternativeCast false)
  let gIkKicked := mustApply gIkDeclImp p0 (.announceKicker true)
  let altChoiceSepOk :=
    ikPriOk &&
    gIkProp.pending == .chooseAlternativeCast p0 .impending &&
    gIkImp.proposedSpell.any (fun pr =>
      pr.chosenAltCast == some .impending && !pr.kicked && pr.cost.manaValue == 1) &&
    gIkDeclImp.pending == .chooseKicker p0 &&
    gIkKicked.proposedSpell.any (fun pr =>
      pr.chosenAltCast == none && pr.kicked && pr.cost.manaValue == 7)
  mustHold "p8_altRepeatable" altRepeatableOk &&
  mustHold "p8.replay" (replayOk #[gSnSquad1]) &&
  mustHold "p8.replay" (replayOk #[gBrRep1]) &&
  mustHold "p8_altChoiceSep" altChoiceSepOk &&
  mustHold "p8.replay" (replayOk #[gIkImp]) &&
  mustHold "p8.replay" (replayOk #[gIkKicked])

#guard
  let bmuPlainDef : CardDef := {
    name := "P8 BmuPlain", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofMana (ManaCost.ofColor .green))]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sacManaArtDef : CardDef := {
    name := "P8 SacAltar", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let remCtrManaArtDef : CardDef := {
    name := "P8 CtrExtractor", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .plusOnePlusOne)
        (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let gBmuRes0 := addPermanent (insertObject g0 bmuPlainDef p0 (.graveyard p0)) elfDorkDef p0 p0
  let elfId := (gBmuRes0.permanentsOf p0).find? (·.name == elfDorkDef.name) |>.get!.id
  let gBmuRes1 := gBmuRes0.recordPutCounters elfId .plusOnePlusOne 1 (some p0) (cause := some testCause)
  let gBmuSac0 := addPermanent gBmuRes1 sacManaArtDef p0 p0
  let bmuCardId := (gBmuSac0.player p0).graveyard.back!
  let gBmuSacProp := mustApply gBmuSac0 p0 (.castWithBeamMeUp bmuCardId elfId)
  let plainTapAllowedOk := (gBmuSacProp.apply p0 (.tapForMana elfId (.colored .green))).isOk
  let selfSacReservedErr :=
    match gBmuSacProp.apply p0 (.tapForMana elfId (.colored .red)) with
    | .error _ => true | .ok _ => false
  let sacArtId := (gBmuSacProp.permanentsOf p0).find? (·.name == sacManaArtDef.name) |>.get!.id
  let sacReservedErr :=
    match gBmuSacProp.apply p0 (.activateManaAbility sacArtId 0 #[.colored .green] #[elfId]) with
    | .error _ => true | .ok _ => false
  let gBmuCtr0 := addPermanent gBmuRes1 remCtrManaArtDef p0 p0
  let gBmuCtrProp := mustApply gBmuCtr0 p0 (.castWithBeamMeUp (gBmuCtr0.player p0).graveyard.back! elfId)
  let ctrArtId := (gBmuCtrProp.permanentsOf p0).find? (·.name == remCtrManaArtDef.name) |>.get!.id
  let ctrAllowedOk :=
    gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell &&
    (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk
  let beamReserveAndPickOk :=
    mustHold "p8_bmu_src" ((gBmuSacProp.manaSourcesForProposed p0 gBmuSacProp.proposedSpell.get!).any (fun (o, _) => o.id == elfId)) &&
    mustHold "p8_bmu_plainTap" plainTapAllowedOk &&
    mustHold "p8_bmu_selfSacErr" selfSacReservedErr &&
    mustHold "p8_bmu_noNonPlainSac" (!gBmuSacProp.hasUsableNonPlainManaAbility p0 gBmuSacProp.proposedSpell) &&
    mustHold "p8_bmu_sacErr" sacReservedErr &&
    mustHold "p8_bmu_ctrHasNonPlain" (gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell) &&
    mustHold "p8_bmu_ctrActOk" (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk &&
    ctrAllowedOk
  mustHold "p8_beamReserveAndPick" beamReserveAndPickOk &&
  mustHold "p8.replay" (replayOk #[gBmuSacProp]) &&
  mustHold "p8.replay" (replayOk #[gBmuCtrProp])

#guard
  -- 4. Crew power multiplier (`effectiveCrewPower`) & negative-power clamping in `Agent` & `ManaSolver`:
  let vehDef : CardDef := {
    name := "P8 Crew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 5), toughness := some (.fixed 5)
    keywords := #[.crew 4]
  }
  let pilotDef : CardDef := {
    creature "P8 DoublePilot" (ManaCost.ofGeneric 2) #[.pilot] 2 2 with
    staticAbilities := #[.ruleModifying none (.game (.crewStationPowerMultiplier .self 2))]
  }
  let negBearDef : CardDef := { bear with name := "P8 NegBear" }
  let gCrew0 :=
    addPermanent (addPermanent (addPermanent g0 vehDef p0 p0) pilotDef p0 p0) negBearDef p0 p0
  let vehId := (gCrew0.permanentsOf p0).find? (·.name == vehDef.name) |>.get!.id
  let pilotObj := (gCrew0.permanentsOf p0).find? (·.name == pilotDef.name) |>.get!
  let negBearId := (gCrew0.permanentsOf p0).find? (·.name == negBearDef.name) |>.get!.id
  let gCrew1 := gCrew0.createEffect (.pump negBearId (-4) 0) (cause := some testCause)
  let negBearObj := gCrew1.object! negBearId
  let agentActVeh :=
    match Agent.choose gCrew1 p0 with
    | some (.activate sid _) => sid == vehId
    | _ => false
  -- Paid crew-cost activated ability (`{G}, Tap creatures with total power >= 4`):
  -- with 1 Elf mana dork + 2/2 double-power Pilot (effective crew power 4), tapping the Elf for `{G}`
  -- still preserves the Crew 4 post-mana cost via `effectiveCrewPowerInt`!
  let paidVehDef : CardDef := {
    name := "P8 PaidCrew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[
        .mana (ManaCost.ofColor .green),
        .tapObjects (.totalPowerAtLeast (.const 4))
          (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])
      ]
      effect := Effect.gainLife 1
    }]
  }
  let gPaidCrew0 :=
    addPermanent (addPermanent (addPermanent g0 paidVehDef p0 p0) pilotDef p0 p0) elfDorkDef p0 p0
  let paidVehId := (gPaidCrew0.permanentsOf p0).find? (·.name == paidVehDef.name) |>.get!.id
  let gPaidCrewProp := mustApply gPaidCrew0 p0 (.activate paidVehId 0)
  let paidCrewProp := gPaidCrewProp.proposedSpell.get!
  let crewMultiplierOk :=
    gCrew1.effectiveCrewPower pilotObj vehId == 4 &&
    gCrew1.effectiveCrewPower negBearObj vehId == 0 &&
    agentActVeh &&
    gPaidCrewProp.hasCostPreservingPaymentSubset (gPaidCrewProp.player p0).manaPool paidCrewProp.cost
      (gPaidCrewProp.manaSourcesForProposed p0 paidCrewProp)
      (gPaidCrewProp.proposedManaSpend paidCrewProp) (some (p0, paidCrewProp))
  -- 5. Non-greedy `Mana.solveTwobridsPay`: spends restricted `{R}`+`{G}` over plain `{W}` for `{2/W}`:
  let creaRestr : ManaSpendRestriction := .onlyForSpells (.hasType .creature)
  let twobridPool : ManaPool := {
    units := #[
      { mana := .colored .white },
      { mana := .colored .red, restriction := some creaRestr },
      { mana := .colored .green, restriction := some creaRestr }
    ]
  }
  let twobridCost : ManaCost := { symbols := #[.twobrid .white] }
  let creaSpend := ManaSpend.forSpell (types := #[.creature])
  let twobridNonGreedyOk :=
    match twobridPool.payUnits? twobridCost creaSpend with
    | some (rem, spent) =>
      spent.size == 2 &&
      spent.all (fun u => u.restriction == some creaRestr) &&
      rem.units == #[{ mana := .colored .white }]
    | none => false
  -- 6. `ManaSolver` flow planner (noncreature preference + `.combination`), binary-searched
  --    `maxAffordableX` on 25 lands, and exact `O(|P|)` forced-source probing on >20 sources:
  let combLandDef : CardDef := {
    name := "P8 SimicComb", types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .green]) (.const 2))
    ]
  }
  let gPlan0 := addPermanent (addPermanent g0 combLandDef p0 p0) elfDorkDef p0 p0
  let combId := (gPlan0.permanentsOf p0).find? (·.name == combLandDef.name) |>.get!.id
  let ugCost : ManaCost := { symbols := #[.colored .blue, .colored .green] }
  let planCombOk :=
    match gPlan0.planStandaloneManaPayment p0 ugCost with
    | some plan =>
      plan.steps.size == 1 && plan.steps[0]!.1.id == combId
    | none => false
  mustHold "p8_crewMultiplier" crewMultiplierOk &&
  mustHold "p8.replay" (replayOk #[gCrew1]) &&
  mustHold "p8.replay" (replayOk #[gPaidCrewProp]) &&
  mustHold "p8_twobridNonGreedy" twobridNonGreedyOk &&
  mustHold "p8_planComb" planCombOk

#guard
  -- 25 Forests paying `{X}{G}` -> `maxAffordableX == 24`:
  let g25 := Id.run do
    let mut g := g0
    for _ in [0 : 25] do
      g := addPermanent g forest p0 p0
    return g
  let xGreenCost : ManaCost := { symbols := #[.x, .colored .green] }
  let maxX25Ok := g25.maxAffordableX p0 xGreenCost == 24
  -- 22 Forests + 1 Island + 1 Mountain (`n = 24 > 20`) paying `{U}{R}`:
  -- `uniquePayingSourceSet` finds exact forced 2-source set `{Island, Mountain}`!
  let g24Ur :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) mountain p0 p0
  let urCost : ManaCost := { symbols := #[.colored .blue, .colored .red] }
  let urSources := g24Ur.manaSources p0
  let forced24Ok :=
    urSources.size == 24 &&
    match g24Ur.uniquePayingSourceSet (g24Ur.player p0).manaPool urCost urSources with
    | some sub =>
      sub.size == 2 &&
      sub.any (fun (o, _) => o.name == "Island") &&
      sub.any (fun (o, _) => o.name == "Mountain")
    | none => false
  -- 22 Forests + 2 Islands (`n = 24 > 20`) paying `{U}`: NOT unique -> `none`:
  let g24UU :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) island p0 p0
  let nonUnique24Ok :=
    (g24UU.uniquePayingSourceSet (g24UU.player p0).manaPool (ManaCost.ofColor .blue) (g24UU.manaSources p0)).isNone
  mustHold "p8_maxX25" maxX25Ok &&
  mustHold "p8_forced24" forced24Ok &&
  mustHold "p8_nonUnique24" nonUnique24Ok

end Part28aG9


end Phase8Regressions

end Mtg.Engine.EventTests
