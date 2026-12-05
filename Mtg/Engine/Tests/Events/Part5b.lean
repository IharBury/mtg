import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkThreePlayer26i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

/-!
## Phase 26 Item 2 — Modal `allowsZeroTargets` & Layer-3 `announceMode`, CR 118.9a,d / 118.14 Sneak / `anyMana` / *The Ur-Sphinx* Ruling 942, multi-mode / `eachOpponent` targeting, and `Agent` mana checks
-/
section Phase26Item2EventAlignment

-- 1. CR 115.1c / 612 / 613.1c / 700.2a–b:
--    Modal `allowsZeroTargets` choosability (`spellModeIsChoosable`, `effectHasEnoughTargets`) and
--    Layer-3 `TextChange` evaluation at `announceMode` `.spell` and resolution.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let zeroMode : Effect := {
    targets := TargetSpec.creature.asUpTo 1
    body := Instruction.destroy (.target 0)
  }
  let reqElfMode : Effect := {
    targets := (.ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])))
    body := Instruction.putPlusOne (.target 0) 1
  }
  let modalZeroDef : CardDef := {
    name := "P26i2 Modal Zero"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := .chooseModes { modes := #[zeroMode, reqElfMode] } } }
  }
  let gEmpty := insertObject miniAfterDraw modalZeroDef p0 (.hand p0)
  let zeroSpellId := (gEmpty.player p0).hand.back!
  -- With 0 creatures on the battlefield, mode 0 (`allowsZeroTargets := true`) is choosable, mode 1 is not:
  let gCast0 := mustApply gEmpty p0 (.cast zeroSpellId)
  let zeroChoosableOk :=
    gEmpty.effectHasEnoughTargets p0 zeroMode &&
    !gEmpty.effectHasEnoughTargets p0 reqElfMode &&
    gCast0.pending == .chooseMode p0 &&
    !(gCast0.apply p0 (.chooseMode 1)).isOk
  let gMode0 := mustApply gCast0 p0 (.chooseMode 0)
  let gDecl0 := mustApply gMode0 p0 .decline
  let gRes0 := mustApply (mustApply gDecl0 p0 .pass) p1 .pass
  -- Layer 3 text change (`Elf` -> `Bear`) on the proposed modal spell makes mode 1 choosable against a Bear:
  let gWithBear := insertObject (addPermanent miniAfterDraw bear p1 p1) modalZeroDef p0 (.hand p0)
  let bearId := (gWithBear.battlefield.filter (·.name == bear.name))[0]!.id
  let bearSpellId := (gWithBear.player p0).hand.back!
  let gCastL3 := mustApply gWithBear p0 (.cast bearSpellId)
  let stackSpellId := gCastL3.proposedSpell.get!.spellId
  let gTextChanged :=
    gCastL3.createEffect
      (.layered (.objects #[stackSpellId]) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let gMode1 := mustApply gTextChanged p0 (.chooseMode 1)
  let gTgt1 := mustApply gMode1 p0 (.target (.permanent bearId))
  let gRes1 := mustApply (mustApply gTgt1 p0 .pass) p1 .pass
  let layer3ModalOk :=
    !(gCastL3.apply p0 (.chooseMode 1)).isOk &&
    (gRes1.object! bearId).status.plusOnePlusOne == 1 &&
    gRes0.stack.isEmpty && gRes1.stack.isEmpty
  mustHold "1.zeroChoosableOk" zeroChoosableOk &&
  mustHold "1.layer3ModalOk" layer3ModalOk &&
  mustHold "1.replay" (replayOk #[gRes0, gRes1])

-- 2. CR 107.3 / 107.4e / 109.5 / 118.8 / 118.9 / 118.9a,d / 118.14 / 400.7h / 608.2g / 701.17c; Ruling 942:
--    Sneak + permission / Flashback rejection, `ManaCost.asAnyMana` (`.x` + `.twobrid`), and *The Ur-Sphinx*.
namespace Part5G24

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

#guard
  -- 2a. `ManaCost.asAnyMana` preserves `.x` and converts `.twobrid` to `{1}`:
  let xTwobridCost : ManaCost := ⟨#[.x, .twobrid .white, .colored .blue]⟩
  let twobridCard : CardDef := {
    name := "P26i2 X Twobrid"
    manaCost := xTwobridCost
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gAny0 := insertObject miniAfterDraw twobridCard p0 .exile
  let exTwobridId := gAny0.objects.back!.id
  let anyPerm : PlayPermission := { player := p0, anyMana := true }
  let computedAnyCost :=
    gAny0.playManaCost { (gAny0.object! exTwobridId) with controller := some p0 } twobridCard
      (origPerm := some anyPerm)
  let nullSummonerDef : CardDef := { bear with name := "P26i2 Null Summoner", staticAbilities := #[.castExiledWithSevenInGraveyard] }
  let gNullBase := (List.range 7).foldl (fun g _ => insertObject g bear p0 (.graveyard p0)) gAny0
  let gNull0 := addPermanent gNullBase nullSummonerDef p0 p0
  let summonerId := (gNull0.battlefield.filter (·.name == nullSummonerDef.name))[0]!.id
  let nullExiledObj : GameObject :=
    { (gNull0.object! exTwobridId) with controller := some p0, exiledBy := some summonerId }
  let computedNullCost := gNull0.playManaCost nullExiledObj twobridCard
  let asAnyManaOk :=
    xTwobridCost.asAnyMana == ⟨#[.x, .generic 2]⟩ &&
    computedAnyCost == ⟨#[.x, .generic 2]⟩ &&
    computedNullCost == ⟨#[.x, .generic 2]⟩
  -- 2b. CR 118.9a: `.castWithSneak` cannot combine with `origPerm` (`withoutManaCost`) or `Flashback`:
  let sneakFlashDef : CardDef := {
    name := "P26i2 Sneak Creature"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    subtypes := #[.ninja]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.flashback CostSpec.empty, .sneak CostSpec.empty]
  }
  let gSnkSetup : Game :=
    let g := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } p0 p0
    let atkId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := mustApply (mustApply (g.beginStep .beginningOfCombat) p0 .pass) p1 .pass
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := mustApply (mustApply g p0 .pass) p1 .pass
    mustApply g p1 (.declareBlockers #[])
  let atkBearId := (gSnkSetup.battlefield.filter (·.name == bear.name))[0]!.id
  let gSnkEx := insertObject gSnkSetup sneakFlashDef p0 .exile
  let exSnkId := gSnkEx.objects.back!.id
  let gSnkPerm :=
    gSnkEx.createEffect
      (.permission (some p0) (.playFromExile exSnkId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gSnkGy := insertObject gSnkSetup sneakFlashDef p0 (.graveyard p0)
  let gySnkId := (gSnkGy.player p0).graveyard.back!
  let gSnkHand := insertObject gSnkSetup sneakFlashDef p0 (.hand p0)
  let handSnkId := (gSnkHand.player p0).hand.back!
  let gSnkLegal := mustApply (mustApply gSnkHand p0 (.castWithSneak handSnkId atkBearId)) p0 .pay
  let sneakAltExclusionOk :=
    !(gSnkPerm.apply p0 (.castWithSneak exSnkId atkBearId)).isOk &&
    !(gSnkGy.apply p0 (.castWithSneak gySnkId atkBearId)).isOk &&
    gSnkLegal.stack.size == 1
  mustHold "2a.asAnyManaOk" asAnyManaOk &&
  mustHold "2b.sneakAltExclusionOk" sneakAltExclusionOk &&
  mustHold "2.replay" (replayOk #[gSnkLegal])

#guard
  -- 2c. *The Ur-Sphinx* Ruling 942: simultaneous mill, `controller` casts up to one milled card per player
  --     (`withoutPaying := true`, sorcery timing ignored, `X = 0`) while the trigger is still on the stack,
  --     and no residual graveyard cast permission persists once the trigger finishes resolving:
  let urSphinxDef : CardDef :=
    fromOracle [
      "The Ur-Sphinx",
      "{6}{W}{U}{B}",
      "Legendary Creature — Sphinx Avatar",
      "10/10",
      "Flying",
      "Whenever one or more Sphinxes you control attack, each player mills that many cards. For each player, you may cast a card that player milled this way without paying its mana cost."
    ]
  let sorcGain3Def : CardDef := {
    name := "P26i2 Milled Sorcery"
    manaCost := ManaCost.ofGeneric 4
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 3 } }
  }
  let sorcXDrawDef : CardDef := {
    name := "P26i2 Milled X Sorcery"
    manaCost := ⟨#[.x, .colored .blue]⟩
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
  }
  let gUr0 : Game :=
    let g := addPermanent miniAfterDraw { urSphinxDef with keywords := #[Keyword.flying, Keyword.haste] } p0 p0
    let g := insertObject g sorcGain3Def p0 (.library p0)
    let g := insertObject g sorcXDrawDef p1 (.library p1)
    mustApply (mustApply (g.beginStep .beginningOfCombat) p0 .pass) p1 .pass
  let sphinxId := (gUr0.battlefield.filter (·.name == "The Ur-Sphinx"))[0]!.id
  let gUrAtk := mustApply gUr0 p0 (.declareAttackers #[sphinxId] none #[] #[])
  -- Pass priority so *The Ur-Sphinx*'s attack trigger begins resolving:
  let gUrTrigRes := mustApply (mustApply gUrAtk p0 .pass) p1 .pass
  -- Trigger is STILL on the stack while `p0` is prompted to cast from `p0`'s milled bucket:
  let bucket0Id :=
    match gUrTrigRes.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, withoutPaying := true, exileInstantSorceryInstead := false, .. }) =>
      if q == p0 && ids.size == 1 then ids[0]! else ⟨0⟩
    | _ => ⟨0⟩
  let triggerOnStackDuringBucket0 :=
    bucket0Id != ⟨0⟩ && !gUrTrigRes.stack.isEmpty && gUrTrigRes.resolvingAbility.isSome
  -- `p0` casts `sorcGain3Def` (`withoutPaying := true`, sorcery during declareAttackers!), which then advances to `p1`'s bucket:
  let gAfterBucket0 := mustApply gUrTrigRes p0 (.cast bucket0Id)
  let bucket1Id :=
    match gAfterBucket0.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, withoutPaying := true, exileInstantSorceryInstead := false, .. }) =>
      if q == p0 && ids.size == 1 then ids[0]! else ⟨0⟩
    | _ => ⟨0⟩
  let triggerStillOnStackDuringBucket1 :=
    bucket1Id != ⟨0⟩ && gAfterBucket0.stack.size == 2 && gAfterBucket0.resolvingAbility.isSome
  -- `p0` declines `p1`'s bucket (`sorcXDrawDef` stays in `p1`'s graveyard); trigger finishes resolving, leaving only `sorcGain3Def` on the stack, and neither `p0` nor `p1` can cast `sorcXDrawDef` from graveyard afterwards:
  let gAfterBucket1 := mustApply gAfterBucket0 p0 .decline
  let urSphinxOk :=
    triggerOnStackDuringBucket0 &&
    triggerStillOnStackDuringBucket1 &&
    gAfterBucket1.pending == .none &&
    gAfterBucket1.stack.size == 1 &&
    (gAfterBucket1.object! gAfterBucket1.stack[0]!.objectId).name == sorcGain3Def.name &&
    !(gAfterBucket1.apply p0 (.cast bucket1Id)).isOk &&
    !(gAfterBucket1.apply p1 (.cast bucket1Id)).isOk
  mustHold "2c.urSphinxOk" urSphinxOk &&
  mustHold "2.replay" (replayOk #[gUrTrigRes]) &&
  mustHold "2.replay" (replayOk #[gAfterBucket0]) &&
  mustHold "2.replay" (replayOk #[gAfterBucket1])

end Part5G24

-- 3. CR 115.1c / 601.2c / 602.2b / 608.2b / 700.2d:
--    Multi-mode variable target structure (*Atlantis Attacks* Teamwork) and `controller := .eachOpponent`
--    per-opponent expansion (*Bilbo's Burglaring* with CR 608.2b per-slot controller check, plus modal activated ability).
namespace Part5G25

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

#guard
  -- 3a. *Atlantis Attacks* cast with Teamwork chooses both modes (1 player slot + 1-or-2 nonland slots):
  let atlantisDef : CardDef :=
    fromOracle [
      "Atlantis Attacks",
      "{5}{U}{U}",
      "Sorcery",
      "Teamwork 4 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 4 or more.)",
      "Choose one. If this spell was cast using teamwork, choose both instead.",
      "• Target player creates a 6/5 blue Leviathan creature token with hexproof.",
      "• Return one or two target nonland permanents to their owners' hands."
    ]
  let bigHelper : CardDef := creature "P26i2 Helper 4/4" ManaCost.empty #[.merfolk] 4 4
  let artDef1 : CardDef := { name := "P26i2 Relic One", types := #[.artifact] }
  let artDef2 : CardDef := { name := "P26i2 Relic Two", types := #[.artifact] }
  let gAtl0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw bigHelper p0 p0) artDef1 p1 p1) artDef2 p1 p1
    insertObject g { atlantisDef with manaCost := ManaCost.empty } p0 (.hand p0)
  let helperId := (gAtl0.battlefield.filter (·.name == bigHelper.name))[0]!.id
  let relic1Id := (gAtl0.battlefield.filter (·.name == artDef1.name))[0]!.id
  let relic2Id := (gAtl0.battlefield.filter (·.name == artDef2.name))[0]!.id
  let atlId := (gAtl0.player p0).hand.back!
  let gAtlCast := mustApply gAtl0 p0 (.cast atlId)
  let gAtlMode := mustApply gAtlCast p0 (.chooseMode 0)
  let gAtlAnnTeam := mustApply gAtlMode p0 (.announceTeamwork true)
  let gAtlTeam := mustApply gAtlAnnTeam p0 (.choosePermanents #[helperId])
  -- Mode 0 takes `Target.player p0`; Mode 1 ("one or two target nonland permanents") accepts either
  -- 1 target via `.target` (auto-skipping optional slot 2) or 2 targets simultaneously via `.targets`:
  let gAtlT0 := mustApply gAtlTeam p0 (.target (.player p0))
  let gAtlT1 := mustApply gAtlT0 p0 (.target (.permanent relic1Id))
  let gAtlRes1 := mustApply (mustApply gAtlT1 p0 .pass) p1 .pass
  let gAtlBoth := mustApply gAtlT0 p0 (.targets #[.permanent relic1Id, .permanent relic2Id])
  let gAtlRes2 := mustApply (mustApply gAtlBoth p0 .pass) p1 .pass
  let atlantisTeamworkOk :=
    gAtlRes1.battlefield.any (fun o => o.controller == some p0 && o.name == "Leviathan") &&
    !(gAtlRes1.battlefield.any (·.id == relic1Id)) &&
    gAtlRes1.battlefield.any (·.id == relic2Id) &&
    (gAtlRes1.player p1).hand.any (fun id => (gAtlRes1.object! id).name == artDef1.name) &&
    gAtlRes2.battlefield.any (fun o => o.controller == some p0 && o.name == "Leviathan") &&
    !(gAtlRes2.battlefield.any (·.id == relic1Id)) &&
    !(gAtlRes2.battlefield.any (·.id == relic2Id))
  -- 3b. *Bilbo's Burglaring* (`controller := .eachOpponent`, `allowsZeroTargets := true`) in 3-player game:
  --     `p0` targets `p1`'s artifact for slot 0 and `p2`'s artifact for slot 1; if `p1`'s artifact changes
  --     control to `p2` before resolution, slot 0 becomes illegal under CR 608.2b while slot 1 still resolves!
  let bilboDef : CardDef :=
    fromOracle [
      "Bilbo's Burglaring",
      "{4}{U}{U}",
      "Sorcery",
      "For each opponent, gain control of up to one target artifact that player controls."
    ]
  let gBilbo0 : Game :=
    let g := (mkThreePlayer26i1 2623).beginStep .precombatMain
    let g := addPermanent (addPermanent g artDef1 p1 p1) artDef2 p2 p2
    insertObject g { bilboDef with manaCost := ManaCost.empty } p0 (.hand p0)
  let bArt1Id := (gBilbo0.battlefield.filter (·.name == artDef1.name))[0]!.id
  let bArt2Id := (gBilbo0.battlefield.filter (·.name == artDef2.name))[0]!.id
  let bilboSpellId := (gBilbo0.player p0).hand.back!
  let gBCast := mustApply gBilbo0 p0 (.cast bilboSpellId)
  -- Slot 0 rejects `bArt2Id` (controlled by `p2`, not `p1`!):
  let slot0RejectsWrongOpp := !(gBCast.apply p0 (.target (.permanent bArt2Id))).isOk
  let gBT0 := mustApply gBCast p0 (.target (.permanent bArt1Id))
  let gBT1 := mustApply gBT0 p0 (.target (.permanent bArt2Id))
  -- Before resolution, `p2` gains control of `bArt1Id` (so `bArt1Id` is still controlled by an opponent,
  -- yet NO LONGER controlled by slot 0's opponent `p1`!):
  let gBShifted :=
    gBT1.createEffect (.layered (.objects #[bArt1Id]) (.control p2) .untilEndOfTurn) (cause := some testCause)
  let gBRes := mustApply (mustApply (mustApply gBShifted p0 .pass) p1 .pass) p2 .pass
  let bilboPerSlotOk :=
    slot0RejectsWrongOpp &&
    gBRes.controlledBy (gBRes.object! bArt1Id) p2 &&
    gBRes.controlledBy (gBRes.object! bArt2Id) p0
  mustHold "3a.atlantisTeamworkOk" atlantisTeamworkOk &&
  mustHold "3.replay" (replayOk #[gAtlRes1]) &&
  mustHold "3.replay" (replayOk #[gAtlRes2]) &&
  mustHold "3b.bilboPerSlotOk" bilboPerSlotOk &&
  mustHold "3.replay" (replayOk #[gBRes])

#guard
  -- 3c. Modal activated ability with `controller := .eachOpponent` expands per-opponent slots at `announceMode` and resolution:
  let modalEachOppActivator : CardDef := {
    name := "P26i2 Modal EachOpp Rod"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      { targets := (.forEachOpponentControlled (.hasType .creature) (.exact 1))
        body := Instruction.tapAndStun .allTargets },
      { body := Instruction.gainLifeFixed 1 }
    ]]
  }
  let gAct0 : Game :=
    let g := mkThreePlayer26i1 2624
    addPermanent (addPermanent (addPermanent g modalEachOppActivator p0 p0) bear p1 p1) hero p2 p2
  let rodId := (gAct0.battlefield.filter (·.name == modalEachOppActivator.name))[0]!.id
  let p1BearId := (gAct0.battlefield.filter (·.name == bear.name))[0]!.id
  let p2HeroId := (gAct0.battlefield.filter (·.name == hero.name))[0]!.id
  let gAct1 := mustApply gAct0 p0 (.activate rodId 0)
  let gActMode0 := mustApply gAct1 p0 (.chooseMode 0)
  let gActT0 := mustApply gActMode0 p0 (.target (.permanent p1BearId))
  let gActT1 := mustApply gActT0 p0 (.target (.permanent p2HeroId))
  let gActRes := mustApply (mustApply (mustApply gActT1 p0 .pass) p1 .pass) p2 .pass
  let modalActivatedEachOppOk :=
    (gActRes.object! p1BearId).status.tapped &&
    (gActRes.object! p1BearId).status.stun == 1 &&
    (gActRes.object! p2HeroId).status.tapped &&
    (gActRes.object! p2HeroId).status.stun == 1
  mustHold "3c.modalActivatedEachOppOk" modalActivatedEachOppOk &&
  mustHold "3.replay" (replayOk #[gActRes])

end Part5G25

-- 4. `Agent.lean` CR 106.6 / 116.2b / 118.9d mana checks:
--    `chooseActivate` rejects creature-only mana for synthetic `.frc .turnFaceUp`,
--    `chooseCast` checks taxes under `withoutManaCost`, and `payGenericOrTapFirstSource` declines
--    when only restricted or insufficient mana is available.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let emptyHand (g : Game) (pl : PlayerId) : Game :=
    (g.player pl).hand.foldl (fun acc hid =>
      (acc.move hid (.graveyard pl) none (cause := some testCause)).1) g
  -- 4a. Face-down Morph permanent with `{1}` morph cost cannot be turned face up using `.creatureSource` mana,
  --     whereas unrestricted `{C}` mana DOES let `Agent.choose` turn it face up:
  let morphDef : CardDef := {
    name := "P26i2 Morph Spy"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    subtypes := #[.elf]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.morph (CostSpec.ofGeneric 1)]
  }
  let gMorphBase : Game :=
    let g := emptyHand (addPermanent miniAfterDraw morphDef p0 p0) p0
    let mid := (g.battlefield.filter (·.name == morphDef.name))[0]!.id
    setFaceDown g mid true
  let morphPermId := (gMorphBase.battlefield.filter (·.status.faceDown))[0]!.id
  let gMorphRestricted :=
    gMorphBase.record (GameEvent.manaAdded gMorphBase.turnNumber p0
      #[{ mana := .colorless, restriction := some .creatureSource }] (cause := some testCause))
  let gMorphUnrestricted := gMorphBase.addMana p0 .colorless 1
  let agentSkipsTurnFaceUpWithCreatureMana :=
    (match Agent.choose gMorphRestricted p0 with | some .pass => true | _ => false) &&
    (match Agent.choose gMorphUnrestricted p0 with
     | some (.activate id 0) => id == morphPermId
     | _ => false)

  -- 4b. Exiled noncreature draw spell with `withoutManaCost := true`:
  --     castable at 0 mana when untaxed, skipped by `chooseCast` at 0 mana under opponent's `{1}` tax:
  let taxPermDef : CardDef := {
    name := "P26i2 Tax Statue"
    types := #[.artifact]
    staticAbilities := #[.opponentsNoncreatureSpellsCostMore]
  }
  let freeSorcDef : CardDef := {
    name := "P26i2 Taxed Free Sorcery"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gUntaxedFree : Game :=
    let g := insertObject (emptyHand miniAfterDraw p0) freeSorcDef p0 .exile
    let exId := g.objects.back!.id
    g.createEffect
      (.permission (some p0) (.playFromExile exId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let untaxedExId := gUntaxedFree.objects.back!.id
  let gTax0 := addPermanent gUntaxedFree taxPermDef p1 p1
  let agentSkipsUnpayableTaxedFreeCast :=
    (match Agent.choose gUntaxedFree p0 with
     | some (.cast id) => id == untaxedExId
     | _ => false) &&
    (match Agent.choose gTax0 p0 with | some .pass => true | _ => false)

  -- 4c. `payGenericOrTapFirstSource` declines without tapping a restricted mana source or single land for `{2}`:
  let instOnlyManaLand : CardDef := {
    name := "P26i2 Spell Haven"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) (restriction := some .instantOrSorcery)]
  }
  let gRestrictedLand := addPermanent miniAfterDraw instOnlyManaLand p0 p0
  let gOneForest := addPermanent miniAfterDraw forest p0 p0
  let payGenericCheckOk :=
    (match Agent.payGenericOrTapFirstSource gRestrictedLand p0 1 with | some .decline => true | _ => false) &&
    (match Agent.payGenericOrTapFirstSource gOneForest p0 2 with | some .decline => true | _ => false) &&
    (match Agent.payGenericOrTapFirstSource gOneForest p0 1 with
     | some (.tapForMana _ _) => true
     | _ => false)

  mustHold "4a.turnFaceUpManaOk" agentSkipsTurnFaceUpWithCreatureMana &&
  mustHold "4b.taxedFreeCastOk" agentSkipsUnpayableTaxedFreeCast &&
  mustHold "4c.payGenericCheckOk" payGenericCheckOk

end Phase26Item2EventAlignment

section Phase26Item3EventAlignment

-- 1. Impending ETB `.time` counter replacements (CR 122.6 / 614.1c / 614.12 / 616.1g / 702.176a)
--    and `GameEvent.enteredBattlefield` matching token `ZoneEvent.created` and rejecting
--    battlefield-to-battlefield `.moved` (CR 111.6 / 614.1c):
#guard
  let p0 : PlayerId := ⟨0⟩
  let impDef : CardDef := {
    bear with
    name := "P26i3 Impending Overlord"
    types := #[.enchantment, .creature]
    keywords := #[.impending 2 CostSpec.empty]
  }
  let samsonDef : CardDef := {
    bear with
    name := "P26i3 Doc Samson"
    staticAbilities := #[.extraCounterOnPermanents]
  }
  -- 1a. Competing `.extraCounterOnPermanents` (+1) and `.modifyCountersPut` (×2) on Impending 2:
  --     pauses on `Pending.chooseReplacement` and enters with `(2 + 1) * 2 = 6` `.time` counters
  --     (single `entersWith`, zero duplicate post-entry `countersPut`, not a creature):
  let g0 := addPermanent (insertObject (emptyHand miniAfterDraw p0) impDef p0 (.hand p0)) samsonDef p0 p0
  let samsonId := (g0.permanentsOf p0).find? (·.name == "P26i3 Doc Samson") |>.get!.id
  let dblSpec : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := some samsonId, counterKind := some .time }
    source := some samsonId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .time) 0 2
  }
  let g1 := g0.createEffect (.replacement dblSpec) (cause := some testCause)
  let impHandId := (g1.player p0).hand[0]!
  let gCast := mustApply (mustApply g1 p0 (.cast impHandId)) p0 (.announceAlternativeCast true)
  let gPaused := passBoth gCast
  let pausedOk :=
    match gPaused.pending with
    | .chooseReplacement chooser choices => chooser == p0 && choices.size == 2
    | _ => false
  -- Choose `+1` first so `(2 + 1) * 2 = 6`:
  let addChoice :=
    match gPaused.pending with
    | .chooseReplacement _ choices =>
      choices.find? (fun rid => rid.kind == .extraCounterOnPermanents) |>.getD choices[0]!
    | _ => default
  let gEntered := mustApply gPaused p0 (.chooseReplacement addChoice)
  let enteredPerm := (gEntered.permanentsOf p0).find? (·.name == "P26i3 Impending Overlord") |>.get!
  let postMoveCountersPut :=
    (gEntered.events.extract gCast.events.size gEntered.events.size).any fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object obj) _ (.put _) _)) => obj.id == some enteredPerm.id
      | _ => false
  let modOk :=
    pausedOk &&
    enteredPerm.status.counterCount .time == 6 &&
    !gEntered.isCreature enteredPerm &&
    gEntered.isEnchantment enteredPerm &&
    !postMoveCountersPut

  -- 1b. Prevention / zeroing (`mult := 0`, e.g. Solemnity or opponent Vorinclex on 1):
  --     `0` placed `.time` counters leaves the permanent a creature immediately (CR 702.176a):
  let gZeroBase := insertObject (emptyHand miniAfterDraw p0) impDef p0 (.hand p0)
  let zeroSpec : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .time }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .time) 0 0
  }
  let gZero0 := gZeroBase.createEffect (.replacement zeroSpec) (cause := some testCause)
  let zeroHandId := (gZero0.player p0).hand[0]!
  let gZeroCast := mustApply (mustApply gZero0 p0 (.cast zeroHandId)) p0 (.announceAlternativeCast true)
  let gZeroEntered := passBoth gZeroCast
  let zeroPerm := (gZeroEntered.permanentsOf p0).find? (·.name == "P26i3 Impending Overlord") |>.get!
  let zeroOk :=
    zeroPerm.status.counterCount .time == 0 &&
    gZeroEntered.isCreature zeroPerm &&
    !gZeroEntered.activeEffects.any (fun (_, eff) => eff == .notACreature zeroPerm.id)

  -- 1c. `GameEvent.enteredBattlefield` matches token `ZoneEvent.created` on `.battlefield`,
  --     rejects non-battlefield `ZoneEvent.created`, matches `.stack → .battlefield` `.moved`,
  --     and rejects `.battlefield → .battlefield` `.moved`:
  let (gTok, _) := miniAfterDraw.createToken p0 Game.humanSoldierToken (cause := some testCause)
  let tokEv? :=
    (gTok.events.extract miniAfterDraw.events.size gTok.events.size).find? fun e =>
      match e.change with
      | .rules (.zone (.created ..)) => true
      | _ => false
  let nonBfObj : EventObject := { id := some ⟨999⟩, name := "Copy", zone := .stack }
  let nonBfCreatedEv : GameEvent := GameEvent.created 1 p0 nonBfObj testCause
  let bfToBfMovedEv : GameEvent :=
    GameEvent.moved 1 { nonBfObj with zone := .battlefield } .battlefield .battlefield (cause := testCause)
  let stackToBfEv? :=
    (gZeroEntered.events.extract gZeroCast.events.size gZeroEntered.events.size).find? fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .stack .battlefield _ _ _ _)) => true
      | _ => false
  let etbEventOk :=
    tokEv?.any (·.enteredBattlefield) &&
    !nonBfCreatedEv.enteredBattlefield &&
    !bfToBfMovedEv.enteredBattlefield &&
    stackToBfEv?.any (·.enteredBattlefield)

  mustHold "1a.impendingModifiedCountersOk" modOk &&
  mustHold "1b.impendingZeroCountersCreatureOk" zeroOk &&
  mustHold "1c.enteredBattlefieldPredicateOk" etbEventOk &&
  mustHold "1.replay" (replayOk #[gEntered, gZeroEntered, gTok])

-- 2. Pause-safe divided damage, tight `startEventIdx` capture across queued
--    steps, and `.opponentsControl` / `!hasSubtype` recipient re-verification (CR 119.9 /
--    120.3f / 608.2c / 616.1 / 702.15b):
namespace Part5G28

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 :=
  match Start.start {
    seats := #[{ name := "P0", deck := testRedDeck },
               { name := "P1", deck := testRedDeck },
               { name := "P2", deck := testRedDeck }]
    startingPlayer := some 0
    seed := 26 } with
  | .ok g => keepOpeningHands g 16
  | .error e => panic! e

private def divLifelinkDef : CardDef := {
  bear with
  name := "P26i3 Lifelink Titan"
  keywords := #[Keyword.lifelink]
  triggeredAbilities := #[.onEnterDealDividedDamage 3 3]
}

private def toughDef : CardDef := {
  bear with
  name := "P26i3 Tough Target"
  power := some (.fixed 1)
  toughness := some (.fixed 8)
}

private def gBase :=
  (addPermanent
    (addPermanent
      (addPermanent g3 divLifelinkDef p0 p0)
      toughDef p1 p1)
    toughDef p2 p2).change (.pushContinuationFrame {})

private def src := (gBase.permanentsOf p0).find? (·.name == "P26i3 Lifelink Titan") |>.get!

private def v1 := (gBase.permanentsOf p1).find? (·.name == "P26i3 Tough Target") |>.get!

private def v2 := (gBase.permanentsOf p2).find? (·.name == "P26i3 Tough Target") |>.get!

private def addTwoDmgReps (g : Game) : Game :=
  let add1 : ReplacementSpec := {
    id := { kind := .addNoncombatDamage, object := some src.id }
    source := some src.id, controller := some p0, affectedPlayer := p0
    kind := .addNoncombatDamage (some src.id) 1 }
  let dbl : ReplacementSpec := {
    id := { kind := .multiplyDamage, object := some v1.id }
    source := some v1.id, controller := some p0, affectedPlayer := p0
    kind := .multiplyDamage (some src.id) 2 }
  (g.createEffect (.replacement add1) (cause := some testCause)).createEffect
    (.replacement dbl) (cause := some testCause)

private def resolveAllRepChoices (g : Game) : Game := Id.run do
  let mut cur := g
  let mut fuel := 16
  while fuel > 0 do
    fuel := fuel - 1
    match cur.pending with
    | .chooseReplacement chooser choices =>
      let pick :=
        choices.find? (fun rid => rid.kind == .addNoncombatDamage) |>.getD choices[0]!
      cur := mustApply cur chooser (.chooseReplacement pick)
    | _ => fuel := 0
  return cur

private def countLifeGainsSince (g : Game) (sIdx : Nat) : Array (PlayerId × Nat) :=
  (g.events.extract sIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => some (q, amt)
    | _ => none

-- 2c. `.opponentsControl` (`onlyOpponentsOf`) and `dealDamageToEachNonSubtypeAndOpponents`
--     (`onlyNonSubtype`) re-verify recipient predicates after `Pending.chooseReplacement` pauses:
private def gReverify0 := addTwoDmgReps gBase

#guard
  -- 2a. `applyTriggeredAbility` `.dividedDamage` pauses across `Pending.chooseReplacement`
  --     and aggregates CR 702.15b lifelink into a single `LifeEvent.gained` (`(2+1)*2 + (1+1)*2 = 10`),
  --     and checks target 2's legality ONLY after target 1's replacement choice completes:
  let gDiv0 := addTwoDmgReps gBase
  let sDiv := gDiv0.events.size
  let divAb : TriggeredAbility := .onEnterDealDividedDamage 3 3
  let gDivPaused :=
    gDiv0.applyTriggeredAbility p0 divAb (some src.id)
      #[Target.permanent v1.id, Target.permanent v2.id] #[2, 1] none none "P26i3 Lifelink Titan"
  let divPausedOk :=
    (match gDivPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    (gDivPaused.object! v2.id).status.damage == 0
  let gDivDone := resolveAllRepChoices gDivPaused
  let divGains := countLifeGainsSince gDivDone sDiv
  -- Also verify mid-pause hexproof on target 2 causes target 2 to be skipped when resumed:
  let gDivHexMid :=
    gDivPaused.createEffect (.keywordsUntilEot v2.id #[Keyword.hexproof]) (cause := some testCause)
  let gDivHexDone := resolveAllRepChoices gDivHexMid
  let divHexGains := countLifeGainsSince gDivHexDone sDiv
  let divTrigOk :=
    divPausedOk &&
    (gDivDone.object! v1.id).status.damage == 6 &&
    (gDivDone.object! v2.id).status.damage == 4 &&
    divGains == #[(p0, 10)] &&
    (gDivHexDone.object! v1.id).status.damage == 6 &&
    (gDivHexDone.object! v2.id).status.damage == 0 &&
    divHexGains == #[(p0, 6)]
  -- 2b. Tight `startEventIdx` capture when queued behind an earlier paused step from the SAME
  --     lifelink source `src`: Step 1 deals `(1+1)*2 = 4` damage + 4 lifelink, then queued
  --     `dealDamageLoseIndestructibleExileTo` deals `(1+1)*2 = 4` damage + 4 lifelink (NOT 8!):
  let gTight0 := addTwoDmgReps gBase
  let sTight := gTight0.events.size
  let gStep1Paused :=
    gTight0.dealDamageToPlayer p1 1 (source := some src) (cause := some testCause)
  let gStep2Queued :=
    gStep1Paused.applyEffect p0 (Effect.dealDamageLoseIndestructibleExile 1) #[.permanent v2.id]
      (sourceId := some src.id)
  let gTightDone := resolveAllRepChoices gStep2Queued
  let tightGains := countLifeGainsSince gTightDone sTight
  -- Also test divided damage queued behind `gStep1Paused`:
  let gDiv7Queued :=
    gStep1Paused.applyTriggeredAbility p0
      { word := .when, pattern := .thisEnters, effect := {
          targets := TargetSpec.dividedDamage .anyTarget 1 1
          body := Instruction.dealDamage .allTargets (.const 1) .this { divided := true } } }
      (some src.id) #[Target.player p2] #[1]
  let gDiv7Done := resolveAllRepChoices gDiv7Queued
  let div7Gains := countLifeGainsSince gDiv7Done sTight
  let tightWindowOk :=
    tightGains == #[(p0, 4), (p0, 4)] &&
    div7Gains == #[(p0, 4), (p0, 4)]
  let gOppPaused :=
    gReverify0.applyEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))) 1 }
      #[] (sourceId := some src.id)
  -- Gain control of `v2` for `p0` while paused after `v1`'s prompt:
  let gOppSteal :=
    gOppPaused.createEffect (.control v2.id p0) (cause := some testCause)
  let gOppDone := resolveAllRepChoices gOppSteal
  let oppReverifyOk :=
    (gOppDone.object! v1.id).status.damage == 4 &&
    (gOppDone.object! v2.id).status.damage == 0
  mustHold "2a.dividedDamageLoopOk" divTrigOk &&
  mustHold "2.replay" (replayOk #[gDivDone]) &&
  mustHold "2.replay" (replayOk #[gDivHexDone]) &&
  mustHold "2b.tightStartEventIdxOk" tightWindowOk &&
  mustHold "2.replay" (replayOk #[gTightDone]) &&
  mustHold "2.replay" (replayOk #[gDiv7Done]) &&
  mustHold "2c.recipientReverifyOk" oppReverifyOk &&
  mustHold "2.replay" (replayOk #[gOppDone])

#guard
  let sNonSub := gReverify0.events.size
  let gNonSubPaused :=
    gReverify0.applyEffect p0
      { body := Instruction.dealDamageFixed
          (.both
            (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .dragon))]))
            .opponents) 1 }
      #[] (sourceId := some src.id)
  -- Phase out `v2` while paused on `src`'s prompt so it is skipped:
  let gNonSubLeft :=
    gNonSubPaused.record (GameEvent.phasedOut gNonSubPaused.turnNumber
      (gNonSubPaused.snapshot (gNonSubPaused.object! v2.id)) (cause := testCause))
  let gNonSubDone := resolveAllRepChoices gNonSubLeft
  let nonSubGains := countLifeGainsSince gNonSubDone sNonSub
  -- `src` (4 dmg), `v1` (4 dmg), `v2` skipped (phased out!), `p1` (4 dmg), `p2` (4 dmg) => single 16 life gain!
  let nonSubReverifyOk :=
    (gNonSubDone.object! v1.id).status.damage == 4 &&
    (gNonSubDone.object! v2.id).status.damage == 0 &&
    nonSubGains == #[(p0, 16)]
  mustHold "2c.recipientReverifyOk" nonSubReverifyOk &&
  mustHold "2.replay" (replayOk #[gNonSubDone])

end Part5G28

-- 3. `.equippedBecomesTapped` (*Hawkeye's Bow*), *Balin, Loremaster*, and *Eye of Jace* LKI
--    (CR 101.3 / 113.7a / 301.5d / 603.3a / 608.2h / 609.3 / 702.15b):
namespace Part5G29

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

#guard
  -- 3a. *Hawkeye's Bow* controlled by `p0` attached to `p1`'s creature `c1`:
  --     tapping `c1` queues `.equippedBecomesTapped` for `p0` (`eqCtrl`), and when attached to
  --     `p0`'s lifelink creature `c0` that leaves the battlefield before resolution, `c0`'s LKI
  --     still deals the 1 damage to `p1` and grants `p0` 1 lifelink life!
  let bowDef : CardDef :=
    fromOracle [
      "Hawkeye's Bow",
      "{R}",
      "Artifact — Equipment",
      "Equipped creature gets +1/+0 and has reach.",
      "Whenever equipped creature becomes tapped, it deals 1 damage to each opponent.",
      "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
    ]
  let llBearDef : CardDef := { bear with name := "P26i3 Lifelink Archer", keywords := #[Keyword.lifelink] }
  let gBow0 :=
    addPermanent (addPermanent (emptyHand miniAfterDraw p0) bowDef p0 p0) bear p1 p1
  let bowId0 := (gBow0.permanentsOf p0).find? (·.name == "Hawkeye's Bow") |>.get!.id
  let oppCreatureId := (gBow0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gBowOnOpp :=
    gBow0.attachSourceTo (gBow0.object! bowId0) (gBow0.object! oppCreatureId) (cause := some testCause)
  let gOppTapped :=
    (gBowOnOpp.becomeTapped (gBowOnOpp.object! oppCreatureId) (cause := some testCause)).receivePriority p0
  let bowQueuedForEqCtrl :=
    gOppTapped.stack.any (fun e =>
      e.controller == p0 && (gOppTapped.object! e.objectId).sourceId == some bowId0)
  let gBowOppResolved := gOppTapped.resolveTop
  let bowOnOppOk :=
    bowQueuedForEqCtrl && (gBowOppResolved.player p1).life == 19
  -- Detached / departed triggering lifelink creature LKI:
  let gBowLki0 :=
    addPermanent (addPermanent (emptyHand miniAfterDraw p0) bowDef p0 p0) llBearDef p0 p0
  let bowId1 := (gBowLki0.permanentsOf p0).find? (·.name == "Hawkeye's Bow") |>.get!.id
  let archerId := (gBowLki0.permanentsOf p0).find? (·.name == "P26i3 Lifelink Archer") |>.get!.id
  let gBowAttached :=
    gBowLki0.attachSourceTo (gBowLki0.object! bowId1) (gBowLki0.object! archerId) (cause := some testCause)
  let gBowTriggered :=
    (gBowAttached.becomeTapped (gBowAttached.object! archerId) (cause := some testCause)).receivePriority p0
  -- Destroy `P26i3 Lifelink Archer` BEFORE Hawkeye's Bow trigger resolves:
  let (gArcherGone, _) := gBowTriggered.move archerId (.graveyard p0) none (cause := some testCause)
  let gBowLkiResolved := gArcherGone.resolveTop
  let bowLkiDmgSrcOk :=
    gBowLkiResolved.events.any fun e =>
      match e.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any (fun pkt => pkt.source.id == some archerId && pkt.amount == 1)
      | _ => false
  let bowLkiOk :=
    bowLkiDmgSrcOk &&
    (gBowLkiResolved.player p1).life == 19 &&
    (gBowLkiResolved.player p0).life == 21
  mustHold "3a.hawkeyeBowLkiOk" bowOnOppOk &&
  mustHold "3.replay" (replayOk #[gBowOppResolved]) &&
  mustHold "3a.hawkeyeBowLkiOk" bowLkiOk &&
  mustHold "3.replay" (replayOk #[gBowLkiResolved])

#guard
  -- 3b. *Balin, Loremaster* LKI: `p0` has `.enduringStory`, Balin has lifelink, Balin triggers
  --     and leaves the battlefield BEFORE the trigger resolves -> accepting `.mayDiscardHandBalin`
  --     discards 2 cards, draws 2 cards, deals 2 damage to `p1` from Balin's LKI, and gains 2 life!
  let balinBase : CardDef :=
    fromOracle [
      "Balin, Loremaster",
      "{3}{R}{R}",
      "Legendary Creature — Dwarf Bard",
      "4/4",
      "Storied (If you control three or more artifacts, legendaries, and/or Sagas, you have an enduring story for the rest of the game.)",
      "Whenever Balin or another Dwarf you control enters, you may discard your hand. Draw X cards, where X is the number of cards discarded this way. If you have an enduring story, Balin deals X damage to each opponent."
    ]
  let balinLlDef : CardDef := {
    balinBase with
    keywords := KeywordAbility.add balinBase.keywords Keyword.lifelink
  }
  let gBalin0 :=
    (insertObject (insertObject (emptyHand miniAfterDraw p0) forest p0 (.hand p0)) forest p0 (.hand p0)).record
      (GameEvent.gainedDesignation miniAfterDraw.turnNumber p0 .enduringStory (cause := some testCause))
  let gBalin1 := addPermanent gBalin0 balinLlDef p0 p0
  let balinId := (gBalin1.permanentsOf p0).find? (·.name == "Balin, Loremaster") |>.get!.id
  let (gBalinGone, _) := gBalin1.move balinId (.graveyard p0) none (cause := some testCause)
  let gBalinPrompt :=
    (gBalinGone.change (.pushContinuationFrame
      { resolvingContext := some (some balinId, p0) })).applyTriggeredAbility
      p0 (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") (some balinId)
  let gBalinDone := mustApply gBalinPrompt p0 .accept
  let balinOk :=
    (gBalinDone.player p0).hand.size == 2 &&
    (gBalinDone.player p1).life == 18 &&
    (gBalinDone.player p0).life == 22
  -- 3c. *Eye of Jace* LKI: with 7+ cards in `p0`'s graveyard and lifelink on *Eye of Jace*,
  --     both normal sacrifice AND pre-check departure deal 2 LKI damage to `p1` (+2 lifelink)
  --     and gain 2 life (`+4` total for `p0`):
  let eyeBase : CardDef :=
    fromOracle [
      "Eye of Jace",
      "{1}",
      "Artifact",
      "At the beginning of your upkeep, surveil 1. Then if there are seven or more cards in your graveyard, sacrifice this artifact, it deals 2 damage to each opponent, and you gain 2 life. (To surveil 1, look at the top card of your library. You may put it into your graveyard.)"
    ]
  let eyeLlDef : CardDef := {
    eyeBase with
    keywords := #[Keyword.lifelink]
  }
  let gEyeBase : Game := Id.run do
    let mut g := addPermanent (emptyHand miniAfterDraw p0) eyeLlDef p0 p0
    for _ in [0:7] do
      g := insertObject g forest p0 (.graveyard p0)
    return g
  let eyeId := (gEyeBase.permanentsOf p0).find? (·.name == "Eye of Jace") |>.get!.id
  let eyeCheckEff : Effect := {
    body := Instruction.ifThen
      (.cmp .ge (.count (.inZones (.graveyardOf .you) .anyObject)) (.const 7))
      (.seq #[Instruction.sacrifice .this, Instruction.dealDamageFixed (.players .opponents) 2, Instruction.gainLifeFixed 2])
  }
  let withEyeCtx (g : Game) : Game :=
    ((g.change (.pushContinuationFrame
      { resolvingContext := some (some eyeId, p0) })).applyAbilityEffect
      p0 eyeCheckEff #[] (some eyeId)).change .popContinuationFrame
  -- Case i: normal sacrifice during `.eyeOfJaceCheck`:
  let gEyeSac := withEyeCtx gEyeBase
  let eyeSacOk :=
    !(gEyeSac.permanentsOf p0).any (·.name == "Eye of Jace") &&
    (gEyeSac.player p1).life == 18 &&
    (gEyeSac.player p0).life == 24
  -- Case ii: *Eye of Jace* removed BEFORE `.eyeOfJaceCheck` runs (CR 101.3 / 608.2h):
  let (gEyeGone, _) := gEyeBase.move eyeId .exile none (cause := some testCause)
  let gEyeDeparted := withEyeCtx gEyeGone
  let eyeDepartedOk :=
    (gEyeDeparted.player p1).life == 18 &&
    (gEyeDeparted.player p0).life == 24
  mustHold "3b.balinLkiOk" balinOk &&
  mustHold "3.replay" (replayOk #[gBalinDone]) &&
  mustHold "3c.eyeOfJaceLkiOk" eyeSacOk &&
  mustHold "3.replay" (replayOk #[gEyeSac]) &&
  mustHold "3c.eyeOfJaceLkiOk" eyeDepartedOk &&
  mustHold "3.replay" (replayOk #[gEyeDeparted])

end Part5G29

end Phase26Item3EventAlignment

/-! ### Phase 26 Item 4: `recordRemoveCounters` routing (6 sites), CR 726.2–3 per-creature /
resolution-controller / idempotent monarch triggers, CR 805.3–7 2HG APNAP / shared-step /
combat triggers, layer-resolved battlefield `g.name`, and dead-scaffolding retirement -/
section Phase26Item4EventAlignment

private def mkThreePlayer26i4 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant26i4 (seed : UInt64 := 2641) (startingSeat : Nat := 0) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "TeamA1", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "TeamA2", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "TeamB1", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "TeamB2", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some startingSeat
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

-- 1. CR 118.3 / 120.3c / 122.1 / 606.4 / 611.2a / 800.4c:
--    Remaining 6 counter-removal sites routed through `Leaving.recordRemoveCounters`
--    immediately expire `.whileSourceHasCounter` effects and exile permanents whose
--    resulting controller has left the game.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let gBase3 := mkThreePlayer26i4 2642
  let pwDef : CardDef := {
    name := "Test Walker 26i4"
    types := #[.planeswalker]
    loyalty := some 2
  }
  -- Helper: create a permanent owned by `p2`, put onto the battlefield under `p1`'s
  -- control (`defaultController = some p1`, with `n` counters of `kind`), grant `p0`
  -- control of it via `.whileSourceHasCounter pid kind`, then have `p1` concede so
  -- `p0` only controls `pid` while it retains `kind` counters (CR 611.2a / 800.4c).
  let setupCounterControl (card : CardDef) (kind : CounterKind) (n : Nat) : Game × ObjectId :=
    let gIns := insertObject gBase3 card p2 (.hand p2)
    let vCard := (gIns.player p2).hand.back!
    let (gPut, pid) := gIns.putOntoBattlefield vCard p1 (cause := some testCause)
    let g1 :=
      if (gPut.object! pid).status.counterCount kind == n then gPut
      else gPut.recordPutCounters pid kind n (byPlayer := some p0) (cause := some testCause)
    let g2 := g1.createEffect
      (.layered (.objects #[pid]) (.control p0) (.whileSourceHasCounter pid kind))
      (cause := some testCause)
    let g3 := g2.concede p1
    (g3, pid)
  let exitedAndExpired (gBefore gAfter : Game) (pid : ObjectId) (kind : CounterKind) : Bool :=
    let slice := gAfter.events.extract gBefore.events.size gAfter.events.size
    let hasRemoved := slice.any fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object eo) k (.removed m) _)) =>
        eo.id == some pid && k == kind && m > 0
      | _ => false
    let hasExpired := slice.any fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) => true
      | _ => false
    let exiledBy800_4c := slice.any fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved before _ .battlefield .exile ..)), some (.gameRule .playerLeftGame) =>
        before.id == some pid
      | _, _ => false
    hasRemoved && hasExpired && exiledBy800_4c &&
      (gAfter.findObject? pid).isNone &&
      (gAfter.followMovedToZone? pid (· == .exile)).isSome

  -- 1a & 1b. Both planeswalker loyalty-removal arms in `Damage.markDamageOn` (normal
  --          and `rep.shieldRemoved && unpreventable`):
  let (gPwNoSrc0, pwNoSrcId) := setupCounterControl pwDef .loyalty 2
  let gPwNoSrc1 := gPwNoSrc0.markDamageOn (gPwNoSrc0.object! pwNoSrcId) 2 ""
  let pwNoSrcOk := exitedAndExpired gPwNoSrc0 gPwNoSrc1 pwNoSrcId .loyalty

  let (gPwWithSrc0, pwWithSrcId) := setupCounterControl pwDef .loyalty 2
  let gPwWithSrc0' := gPwWithSrc0.recordPutCounters pwWithSrcId .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gPwWithSrc1 := gPwWithSrc0'.markDamageOn (gPwWithSrc0'.object! pwWithSrcId) 2 "" (unpreventable := true)
  let pwWithSrcOk := exitedAndExpired gPwWithSrc0' gPwWithSrc1 pwWithSrcId .loyalty

  -- 1c. `ActivationCosts.payRemoveIndestructibleCounter`:
  let (gInd0, indId) := setupCounterControl bear .indestructible 1
  let gInd1 :=
    match gInd0.payRemoveIndestructibleCounter (gInd0.object! indId) (some indId) with
    | Except.ok g' => g'
    | Except.error _ => gInd0
  let indOk := exitedAndExpired gInd0 gInd1 indId .indestructible

  -- 1d. `ActivationCosts.payActivationExtraCosts` `removeStoryCounter`:
  let (gStory0, storyId) := setupCounterControl bear .story 1
  let storyAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self]
    effect := {}
  }
  let gStory1 :=
    match gStory0.payActivationExtraCosts p0 storyId false false (ab := some storyAb) with
    | Except.ok g' => g'
    | Except.error _ => gStory0
  let storyOk := exitedAndExpired gStory0 gStory1 storyId .story

  -- 1e. `ActivationCosts.payActivationExtraCosts` `removePlusOnes > 0` (and `0` no-op):
  let (gPlus0, plusId) := setupCounterControl bear .plusOnePlusOne 2
  let plusAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters .anyNumber (some .plusOnePlusOne) .self], effect := {} }
  let gPlusNoop :=
    match gPlus0.payActivationExtraCosts p0 plusId false false (ab := some plusAb) (removePlusOnes := 0) with
    | Except.ok g' => g'
    | Except.error _ => gPlus0
  let plusNoopOk :=
    !(gPlusNoop.events.extract gPlus0.events.size gPlusNoop.events.size).any (fun e =>
      match e.change with | .rules _ => true | _ => false) &&
    (gPlusNoop.object! plusId).isOnBattlefield &&
    (gPlusNoop.object! plusId).status.plusOnePlusOne == 2
  let gPlus1 :=
    match gPlus0.payActivationExtraCosts p0 plusId false false (ab := some plusAb) (removePlusOnes := 2) with
    | Except.ok g' => g'
    | Except.error _ => gPlus0
  let plusOk := plusNoopOk && exitedAndExpired gPlus0 gPlus1 plusId .plusOnePlusOne

  -- 1f. `Casting.payLoyaltyCost` (`k < 0`):
  let (gLoy0, loyId) := setupCounterControl pwDef .loyalty 2
  let gLoy1 := gLoy0.payLoyaltyCost p0 (gLoy0.object! loyId) (.minus 2) (forObject := some loyId)
  let loyOk := exitedAndExpired gLoy0 gLoy1 loyId .loyalty

  mustHold "1a.pwNoSrcOk" pwNoSrcOk &&
  mustHold "1b.pwWithSrcOk" pwWithSrcOk &&
  mustHold "1c.indOk" indOk &&
  mustHold "1d.storyOk" storyOk &&
  mustHold "1e.plusOk" plusOk &&
  mustHold "1f.loyOk" loyOk &&
  mustHold "1.replay"
    (replayOk #[gPwNoSrc1, gPwWithSrc1, gInd1, gStory1, gPlusNoop, gPlus1, gLoy1])

-- 2. CR 603.2c,e / 608.2h / 726.2–3 (Rulings 935, 940):
--    Per-creature monarch combat-damage triggers, resolution-time battlefield controller
--    with LKI fallback, and idempotent `.monarch` resolution when `heir` is already monarch.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let combatCause : EventCause := .turnBased (.dealCombatDamage false)
  let g3 := (mkThreePlayer26i4 2643).becomeMonarch p0
  let g3TwoBears := addPermanent (addPermanent g3 bear p1 p1) bear p1 p1
  let p1Bears := g3TwoBears.permanentsOf p1
  let b1 := p1Bears[0]!.id
  let b2 := p1Bears[1]!.id
  -- Both creatures controlled by `p1` deal combat damage to the monarch (`p0`) in one batch:
  let gHit := g3TwoBears.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) p0 2 true (cause := combatCause))
    g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b2)) p0 2 true (cause := combatCause))
  let twoPerCreatureQueued :=
    gHit.waitingTriggers.size == 2 &&
    gHit.waitingTriggers[0]!.causeId == some b1 &&
    gHit.waitingTriggers[1]!.causeId == some b2 &&
    gHit.waitingTriggers.all (fun w => w.causeController == some p1)

  -- 2a. Idempotent resolution when `p1` still controls both creatures (CR 726.3):
  let gPrio := gHit.receivePriority p0
  let gStacked := mustApply gPrio p0 (.stackTriggers #[0, 1])
  let sIdemp := gStacked.events.size
  let gIdemp1 := gStacked.resolveTop
  let gIdemp2 := gIdemp1.resolveTop
  let becameEvents := (gIdemp2.events.extract sIdemp gIdemp2.events.size).filter fun e =>
    match e.change with
    | .rules (.player (.becameMonarch ..)) => true
    | _ => false
  let idempOk :=
    (gIdemp2.player p1).isMonarch &&
    becameEvents.size == 1

  -- 2b. Resolution-time controller change on top trigger (`b2` -> `p2`) + LKI fallback
  --     when `b1` leaves the battlefield before the bottom trigger resolves (Ruling 935):
  let gStolen := gStacked.createEffect (.layered (.objects #[b2]) (.control p2) .untilEndOfTurn)
  let (gStolenAndExiled, _) := gStolen.move b1 .exile none (cause := some testCause)
  let gResTop := gStolenAndExiled.resolveTop
  let topGaveP2Monarch := (gResTop.player p2).isMonarch && !(gResTop.player p1).isMonarch
  let gResBot := gResTop.resolveTop
  let botLkiGaveP1Monarch := (gResBot.player p1).isMonarch && !(gResBot.player p2).isMonarch

  mustHold "2.twoPerCreatureQueued" twoPerCreatureQueued &&
  mustHold "2a.idempOk" idempOk &&
  mustHold "2b.resolutionCtrlAndLkiOk" (topGaveP2Monarch && botLkiGaveP1Monarch) &&
  mustHold "2.replay" (replayOk #[gIdemp2, gResBot])

-- 3. CR 103.1a / 805.3 / 805.4 / 805.4a,b,d / 805.6–7:
--    2HG starting-team seat normalization, `apnapPlayers` active-team ordering,
--    shared-step trigger gating across teammates, and `firstOfTheirDrawStep` / `firstOfYourDrawStep`.
namespace Part5G32

-- 3a. `Start.startWithRng` normalizes `startingPlayer := some 1` to Team A's first seat `⟨0⟩`:
private def gStartNorm := mkTwoHeadedGiant26i4 2644 (startingSeat := 1)

-- 3c. Shared-step triggers fire for both teammates on the first/final seat and not twice:
private def upkeepWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourUpkeep { body := Instruction.gainLifeFixed 1 }]
}

private def mainWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourFirstMain { body := Instruction.gainLifeFixed 1 }]
}

private def combatWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourBeginCombat { body := Instruction.gainLifeFixed 1 }]
}

private def endWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourEndStep { body := Instruction.gainLifeFixed 1 }]
}

private def eachUpkeepWatcher : CardDef := {
  name := "Each Upkeep 26i4"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepEachUpkeep { body := Instruction.gainLifeFixed 1 }]
}

private def eachEndWatcher : CardDef := {
  name := "Each End 26i4"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepEachEndStep { body := Instruction.gainLifeFixed 1 }]
}

private def g2hg :=
  addPermanent (addPermanent (addPermanent (addPermanent
    (addPermanent (addPermanent (addPermanent (addPermanent
      (addPermanent (addPermanent gStartNorm
        (upkeepWatcher "Up0") ⟨0⟩ ⟨0⟩)
        (upkeepWatcher "Up1") ⟨1⟩ ⟨1⟩)
      (mainWatcher "Main0") ⟨0⟩ ⟨0⟩)
      (mainWatcher "Main1") ⟨1⟩ ⟨1⟩)
    (combatWatcher "Comb0") ⟨0⟩ ⟨0⟩)
    (combatWatcher "Comb1") ⟨1⟩ ⟨1⟩)
  (endWatcher "End0") ⟨0⟩ ⟨0⟩)
  (endWatcher "End1") ⟨1⟩ ⟨1⟩)
  eachUpkeepWatcher ⟨2⟩ ⟨2⟩)
  eachEndWatcher ⟨2⟩ ⟨2⟩

#guard
  let startNormOk := gStartNorm.startingPlayer == ⟨0⟩ && gStartNorm.activePlayer == ⟨0⟩
  -- 3b. `apnapPlayers` places all living members of the active team first in seat order:
  let gSeat1Active := gStartNorm.record (GameEvent.turnBegan gStartNorm.turnNumber ⟨1⟩ false)
  let gSeat3Active := gStartNorm.record (GameEvent.turnBegan (gStartNorm.turnNumber + 1) ⟨3⟩ false)
  let apnapOk :=
    gStartNorm.apnapPlayers == #[⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] &&
    gSeat1Active.apnapPlayers == #[⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] &&
    gSeat3Active.apnapPlayers == #[⟨2⟩, ⟨3⟩, ⟨0⟩, ⟨1⟩]
  -- Seat 0 (`isSharedTurnFirstSeat = true`, `isSharedTurnFinalSeat = false`):
  let gUp0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .upkeep ⟨0⟩)
  let gMain0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .precombatMain ⟨0⟩)
  let gComb0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .beginningOfCombat ⟨0⟩)
  let gEnd0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .end ⟨0⟩)
  let seat0StepsOk :=
    gUp0.waitingTriggers.size == 3 &&
    gMain0.waitingTriggers.size == 2 &&
    gComb0.waitingTriggers.size == 2 &&
    gEnd0.waitingTriggers.isEmpty
  mustHold "3a.startNormOk" startNormOk &&
  mustHold "3b.apnapOk" apnapOk &&
  mustHold "3c.sharedStepsOk" seat0StepsOk &&
  mustHold "3.replay" (replayOk #[gUp0]) &&
  mustHold "3.replay" (replayOk #[gMain0]) &&
  mustHold "3.replay" (replayOk #[gComb0])

#guard
  -- Seat 1 (`isSharedTurnFirstSeat = false`, `isSharedTurnFinalSeat = true`):
  let g2hgSeat1 := g2hg.startNextTurn
  let gUp1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .upkeep ⟨1⟩)
  let gMain1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .precombatMain ⟨1⟩)
  let gComb1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .beginningOfCombat ⟨1⟩)
  let gComb1Extra :=
    ((g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.phaseEnded g2hgSeat1.turnNumber .combat)).record
      (GameEvent.stepped g2hgSeat1.turnNumber .beginningOfCombat ⟨1⟩)
  let gEnd1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .end ⟨1⟩)
  let seat1StepsOk :=
    gUp1.waitingTriggers.isEmpty &&
    gMain1.waitingTriggers.isEmpty &&
    gComb1.waitingTriggers.isEmpty &&
    gComb1Extra.waitingTriggers.size == 2 &&
    gEnd1.waitingTriggers.size == 3
  -- 3d. `firstOfTheirDrawStep` is `true` for teammate `⟨1⟩`'s first draw during the shared draw step (CR 805.4b):
  let gDrawStep := gStartNorm.record (GameEvent.stepped gStartNorm.turnNumber .draw ⟨0⟩)
  let sDraw1 := gDrawStep.events.size
  let gDrawn1 := gDrawStep.draw ⟨1⟩ 1
  let firstDrawMarked :=
    (gDrawn1.events.extract sDraw1 gDrawn1.events.size).any fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library ⟨1⟩) (.hand ⟨1⟩) (.draw 1 true) (some ⟨1⟩) ..)) => true
      | _ => false
  mustHold "3c.sharedStepsOk" seat1StepsOk &&
  mustHold "3.replay" (replayOk #[gComb1Extra]) &&
  mustHold "3.replay" (replayOk #[gEnd1]) &&
  mustHold "3d.firstDrawMarked" firstDrawMarked &&
  mustHold "3.replay" (replayOk #[gDrawn1])

end Part5G32

-- 4. CR 301.5d / 506.5–6 / 508.3d / 603.2c / 613.1a,c:
--    Battle-excluded attack triggers, cross-controller `.equippedAttacksAlone`,
--    layer-resolved battlefield `g.name`, and 88-field `ContinuationFrame` witness.
namespace Part5G33

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := mkThreePlayer26i4 2645
  let battleDef : CardDef := {
    name := "Test Battle 26i4"
    types := #[.battle]
    defense := some 4
  }
  let aloneWatcher : CardDef := {
    name := "Alone Watcher 26i4"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .creatureYouControlAttacksPlayerAlone { body := Instruction.gainLifeFixed 1 }]
  }
  let twoWatcher : CardDef := {
    name := "Two Watcher 26i4"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .youAttackWithTwoOrMoreToPlayer { body := Instruction.gainLifeFixed 1 } (grouping := .perPlayerInBatch)]
  }
  let eqAloneDef : CardDef := {
    name := "Cross Equipment 26i4"
    types := #[.artifact]
    subtypes := #[.equipment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .equippedAttacksAlone { body := Instruction.gainLifeFixed 1 }]
  }
  let gBattle0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
      battleDef p1 p1) aloneWatcher p0 p0) twoWatcher p0 p0) bear p0 p0) bear p0 p0
  let battleId := (gBattle0.permanentsOf p1).find? (·.name == "Test Battle 26i4") |>.get!.id
  let p0Bears := (gBattle0.permanentsOf p0).filter (·.name == bear.name)
  let a1 := p0Bears[0]!.id
  let a2 := p0Bears[1]!.id
  -- 4a. Two creatures attacking a battle trigger neither `.creatureYouControlAttacksPlayerAlone`
  --     nor `.youAttackWithTwoOrMoreToPlayer` (CR 506.6 / 508.3d):
  let gAtkBattle :=
    ((gBattle0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gBattle0.turnNumber p0 #[
        (gBattle0.snapshot (gBattle0.object! a1), .battle battleId),
        (gBattle0.snapshot (gBattle0.object! a2), .battle battleId)
      ]))
  let battleExcludedOk := gAtkBattle.waitingTriggers.isEmpty
  -- One creature attacking `p1` and one creature attacking `battleId` triggers
  -- `.creatureYouControlAttacksPlayerAlone` for `a1`, and not `.youAttackWithTwoOrMoreToPlayer`:
  let gAtkSplit :=
    ((gBattle0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gBattle0.turnNumber p0 #[
        (gBattle0.snapshot (gBattle0.object! a1), .player p1),
        (gBattle0.snapshot (gBattle0.object! a2), .battle battleId)
      ]))
  let splitAloneOk :=
    gAtkSplit.waitingTriggers.size == 1 &&
    gAtkSplit.waitingTriggers[0]!.pattern == .creatureYouControlAttacksPlayerAlone &&
    gAtkSplit.waitingTriggers[0]!.causeId == some a1
  -- Two creatures attacking `p1` and two creatures attacking `p2` queue `.youAttackWithTwoOrMoreToPlayer`
  -- twice (once per attacked player, CR 508.3d / 603.2c):
  let gFourBears := addPermanent (addPermanent gBattle0 bear p0 p0) bear p0 p0
  let fourIds := ((gFourBears.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let gAtkTwoPlayers :=
    ((gFourBears.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gFourBears.turnNumber p0 #[
        (gFourBears.snapshot (gFourBears.object! fourIds[0]!), .player p1),
        (gFourBears.snapshot (gFourBears.object! fourIds[1]!), .player p1),
        (gFourBears.snapshot (gFourBears.object! fourIds[2]!), .player p2),
        (gFourBears.snapshot (gFourBears.object! fourIds[3]!), .player p2)
      ]))
  let twoOrMoreCount :=
    (gAtkTwoPlayers.waitingTriggers.filter (·.pattern == .youAttackWithTwoOrMoreToPlayer)).size
  let twoPlayersOk := twoOrMoreCount == 2
  -- 4b. `.equippedAttacksAlone` fires for `p1`'s Equipment attached to `p0`'s sole attacker (CR 301.5d / 506.5):
  let gEq0 := addPermanent gBattle0 eqAloneDef p1 p1
  let eqId := (gEq0.permanentsOf p1).find? (·.name == "Cross Equipment 26i4") |>.get!.id
  let gEqAttached := gEq0.attachSourceTo (gEq0.object! eqId) (gEq0.object! a1)
  let gEqAlone :=
    ((gEqAttached.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gEqAttached.turnNumber p0 #[
        (gEqAttached.snapshot (gEqAttached.object! a1), .player p1)
      ]))
  let eqAloneOk :=
    gEqAlone.waitingTriggers.any (fun w =>
      w.pattern == .equippedAttacksAlone && w.controller == p1 && w.source.id == eqId)
  -- 4c. Layer-resolved `g.name` on battlefield permanents (CR 613.1a,c / 707.2):
  let copyCard : CardDef := { bear with name := "Copied Hero" }
  let gRenamed := gBattle0.createEffect (.layered (.objects #[a1]) (.copy copyCard) .untilEndOfTurn)
  let gExiledRenamed :=
    gRenamed.applyEffect p0 { targets := .creature, body := Instruction.exile (.target 0) } #[.permanent a1]
  let renamedLogOk := gExiledRenamed.log.any (· == "Copied Hero is exiled")
  mustHold "4a.battleAndTwoPlayersOk" battleExcludedOk &&
  mustHold "4.replay" (replayOk #[gAtkBattle]) &&
  mustHold "4a.battleAndTwoPlayersOk" splitAloneOk &&
  mustHold "4.replay" (replayOk #[gAtkSplit]) &&
  mustHold "4a.battleAndTwoPlayersOk" twoPlayersOk &&
  mustHold "4.replay" (replayOk #[gAtkTwoPlayers]) &&
  mustHold "4b.eqAloneOk" eqAloneOk &&
  mustHold "4.replay" (replayOk #[gEqAlone]) &&
  mustHold "4c.renamedLogOk" renamedLogOk &&
  mustHold "4.replay" (replayOk #[gExiledRenamed])

#guard
  -- 4d. Exhaustive `ContinuationFrame` witness (27 unified fields after Phase 12 dead-field retirement):
  let cf27 : ContinuationFrame := {
    pendingDrawAfterScry := none
    recentTokenIds := #[]
    pendingFreeCopies := none
    pendingMayCastFromExile := none
    postCastCleanup := none
    surveilReturnMvAtMost := none
    conniveSource := none
    thirstDiscardsLeft := 0
    thirstDiscardType := .artifact
    pendingDiscardsLeft := 0
    discardCountPerPlayer := 0
    discardBatch := none
    stagedAttackTokenBatches := #[]
    resolvingContext := none
    stashedCause := none
    resolvingSpell := none
    resolvingAbility := none
    resolvingModes := none
    resolvingDivision := #[]
    resolvingSkippedSlots := #[]
    afterRandom := .none
    resolutionFinish := none
    pendingResolvedEvent := none
    stepEnv := #[]
  }
  mustHold "4d.cf27Ok" (cf27 == {})

end Part5G33

end Phase26Item4EventAlignment

end Mtg.Engine.EventTests
