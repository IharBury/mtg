import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 8 (PR #584 review round 3): `combatDamageCreatesTreasure` (including
attached Reaver Cleaver), `ironFistTapGrants`, `canBlock` (`printed.cantBlock`
vs `.cantBlockUntilEot`), and `wardCostsOn` (printed ward, ward statics,
attached ward Equipment, and lord ward) all evaluate in Layer 6 timestamp
order (CR 613.1f / 613.7 / 702.21). -/
namespace Part1G15

private def c1 : EventCause := .oneShotEffect (some ⟨1001⟩) none (some me)

private def c2 : EventCause := .oneShotEffect (some ⟨1002⟩) none (some me)

private def c3 : EventCause := .oneShotEffect (some ⟨1003⟩) none (some me)

#guard
  let c4 : EventCause := .oneShotEffect (some ⟨1004⟩) none (some me)
  -- 1. `combatDamageCreatesTreasure` & Reaver Cleaver timestamp ordering
  let cleaverDef : CardDef :=
    { name := "Test Cleaver"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedGetsTrampleAndCombatTreasures 1 1] }
  let gTr0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me) cleaverDef me me
  let atk := (gTr0.battlefield.filter (·.name == "Event Bear"))[0]!
  let cleaver := (gTr0.battlefield.filter (·.name == "Test Cleaver"))[0]!
  let gTrPre :=
    ((gTr0.markAttacking atk.id).record
      (GameEvent.attached gTr0.turnNumber (gTr0.snapshot cleaver) atk.id (cause := c1))).createEffect
      (.combatDamageCreatesTreasureUntilEot atk.id) (cause := some c1)
  let gTrLost :=
    gTrPre.createEffect (.losesAbilitiesUntilEot atk.id) (cause := some c2)
  let gTrLostCombat :=
    (((gTrLost.record (GameEvent.rules gTrLost.turnNumber
      (.combat (.damageAssigned false true #[{ source := atk.id, toPlayer := 2 }]))
      (.turnBased (.assignCombatDamage false)))).dealAssignedCombatDamage).receivePriority me).resolveTop
  let gTrRe :=
    gTrLost.record (GameEvent.attached gTrLost.turnNumber (gTrLost.snapshot (gTrLost.object! cleaver.id)) atk.id (cause := c3))
  let gTrReCombat :=
    (((gTrRe.record (GameEvent.rules gTrRe.turnNumber
      (.combat (.damageAssigned false true #[{ source := atk.id, toPlayer := 2 }]))
      (.turnBased (.assignCombatDamage false)))).dealAssignedCombatDamage).receivePriority me).resolveTop
  let gTrPostEff :=
    gTrLost.createEffect (.combatDamageCreatesTreasureUntilEot atk.id) (cause := some c4)
  let countTreasures (g : Game) : Nat :=
    (g.permanentsOf me).filter (fun o => g.hasSubtype o .treasure) |>.size
  let treasureOk :=
    (gTrPre.triggeredAbilities (gTrPre.object! atk.id)).size == 2 &&
    (gTrLost.triggeredAbilities (gTrLost.object! atk.id)).isEmpty &&
    countTreasures gTrLostCombat == 0 &&
    (gTrRe.triggeredAbilities (gTrRe.object! atk.id)).size == 1 &&
    countTreasures gTrReCombat == 2 &&
    (gTrPostEff.triggeredAbilities (gTrPostEff.object! atk.id)).size == 1
  -- 2. `ironFistTapGrants` timestamp ordering (effect removal + Aura removal)
  let stripAuraDef : CardDef :=
    { name := "Strip Aura"
      types := #[.enchantment]
      subtypes := #[.aura]
      staticAbilities := #[.enchantedLosesAbilitiesCantUntap] }
  let gFist0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me) stripAuraDef me me
  let fist := (gFist0.battlefield.filter (·.name == "Event Bear"))[0]!
  let stripAura := (gFist0.battlefield.filter (·.name == "Strip Aura"))[0]!
  let gFistPre :=
    (gFist0.createEffect (.ironFistTapUntilEot fist.id) (cause := some c1)).createEffect
      (.ironFistTapUntilEot fist.id) (cause := some c1)
  let gFistLost :=
    gFistPre.createEffect (.losesAbilitiesUntilEot fist.id) (cause := some c2)
  let gFistPost :=
    gFistLost.createEffect (.ironFistTapUntilEot fist.id) (cause := some c3)
  let gFistAuraLost :=
    gFistPost.record (GameEvent.attached gFistPost.turnNumber (gFistPost.snapshot (gFistPost.object! stripAura.id)) fist.id (cause := c4))
  let ironFistOk :=
    gFistPre.ironFistTapGrants (gFistPre.object! fist.id) == 2 &&
    gFistLost.ironFistTapGrants (gFistLost.object! fist.id) == 0 &&
    gFistPost.ironFistTapGrants (gFistPost.object! fist.id) == 1 &&
    gFistAuraLost.ironFistTapGrants (gFistAuraLost.object! fist.id) == 0
  treasureOk &&
  allRulesEventsClassified gTrReCombat &&
  ironFistOk &&
  allRulesEventsClassified gFistAuraLost

#guard
  let opp : PlayerId := ⟨1⟩
  -- 3. `canBlock`: `printed.cantBlock` is removed in Layer 6, `.cantBlockUntilEot` is not
  let cantBlockDef : CardDef :=
    { (creature "Reluctant Blocker" ManaCost.empty #[.human] 2 2) with
      staticAbilities := #[.cantBlock] }
  let gBlk0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) bear me me) cantBlockDef opp opp
  let attacker := (gBlk0.battlefield.filter (·.name == "Event Bear"))[0]!
  let blocker := (gBlk0.battlefield.filter (·.name == "Reluctant Blocker"))[0]!
  let gBlkAtk := gBlk0.markAttacking attacker.id (some (.player opp))
  let gBlkLost := gBlkAtk.createEffect (.losesAbilitiesUntilEot blocker.id) (cause := some c1)
  let gBlkRule := gBlkLost.createEffect (.cantBlockUntilEot blocker.id) (cause := some c2)
  let gBlkRuleThenLost :=
    (gBlkAtk.createEffect (.cantBlockUntilEot blocker.id) (cause := some c1)).createEffect
      (.losesAbilitiesUntilEot blocker.id) (cause := some c2)
  let canBlockOk :=
    !gBlkAtk.canBlock (gBlkAtk.object! blocker.id) (gBlkAtk.object! attacker.id) &&
    gBlkLost.canBlock (gBlkLost.object! blocker.id) (gBlkLost.object! attacker.id) &&
    !gBlkRule.canBlock (gBlkRule.object! blocker.id) (gBlkRule.object! attacker.id) &&
    !gBlkRuleThenLost.canBlock (gBlkRuleThenLost.object! blocker.id) (gBlkRuleThenLost.object! attacker.id)
  -- 4. `wardCostsOn`: printed ward, ward statics, attached ward Equipment, and lord ward
  let wardHeroDef : CardDef :=
    { (creature "Ward Hero" ManaCost.empty #[.hero] 3 3) with
      supertypes := #[.legendary]
      keywords := #[.ward (CostSpec.ofGeneric 2), .ward (CostSpec.discardCardOrPayGeneric 1)] }
  let wardEqDef : CardDef :=
    { name := "Ward Cloak"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedCreatureGetsAndWard 1 1 3] }
  let wardLordDef : CardDef :=
    { (creature "Ward Lord" ManaCost.empty #[.advisor] 2 2) with
      staticAbilities := #[.legendaryCreaturesGetAndWard 1 1 4] }
  let gWd0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) wardLordDef me me)
        wardHeroDef me me)
      wardEqDef me me
  let wHero := (gWd0.battlefield.filter (·.name == "Ward Hero"))[0]!
  let wCloak := (gWd0.battlefield.filter (·.name == "Ward Cloak"))[0]!
  let wLord := (gWd0.battlefield.filter (·.name == "Ward Lord"))[0]!
  let gWdPre :=
    gWd0.record (GameEvent.attached gWd0.turnNumber (gWd0.snapshot wCloak) wHero.id (cause := c1))
  let preWards := gWdPre.wardCostsOn (gWdPre.object! wHero.id)
  let gWdLost :=
    gWdPre.createEffect (.losesAbilitiesUntilEot wHero.id) (cause := some c2)
  let lostWards := gWdLost.wardCostsOn (gWdLost.object! wHero.id)
  let gWdRe :=
    addPermanent
      (gWdLost.record (GameEvent.attached gWdLost.turnNumber (gWdLost.snapshot (gWdLost.object! wCloak.id)) wHero.id (cause := c3)))
      wardLordDef me me
  let reWards := gWdRe.wardCostsOn (gWdRe.object! wHero.id)
  let gWdLordLost :=
    gWdPre.createEffect (.losesAbilitiesUntilEot wLord.id) (cause := some c2)
  let lordLostWards := gWdLordLost.wardCostsOn (gWdLordLost.object! wHero.id)
  let wardOk :=
    preWards.size == 4 &&
    preWards.contains (CostSpec.ofGeneric 2) &&
    preWards.contains (CostSpec.discardCardOrPayGeneric 1) &&
    preWards.contains (CostSpec.ofGeneric 3) &&
    preWards.contains (CostSpec.ofGeneric 4) &&
    lostWards.isEmpty &&
    reWards == #[CostSpec.ofGeneric 3, CostSpec.ofGeneric 4] &&
    lordLostWards.size == 3 &&
    !lordLostWards.contains (CostSpec.ofGeneric 4)
  canBlockOk &&
  wardOk &&
  allRulesEventsClassified gWdRe

end Part1G15


/- Phase 8 (PR #584 review round 4): `cantLoseGame` (battlefield + command zone),
`opponentsCantWin`, `unspentManaBecomesColorless`, `planeswalkersYouControlHave`
(timestamp order + Layer 4 `isPlaneswalker`), `grantedManaAbilities`
(`otherSubtypeHaveTapAddOneOf` + `grantCreaturesTapAddAnyColor` in timestamp
order), and `intrinsicLandMana` / `landsCouldProduce` (`grantLandsTapAnyColor` +
land ability removal) all obey Layer 6 (CR 104.2a / 106.7 / 605.1a / 613.1f / 613.7). -/
namespace Part1G16

private def c1 : EventCause := .oneShotEffect (some ⟨1101⟩) none (some me)

private def c2 : EventCause := .oneShotEffect (some ⟨1102⟩) none (some me)

#guard
  let opp : PlayerId := ⟨1⟩
  -- 1. `cantLoseGame` & `opponentsCantWin` (battlefield + command zone)
  let angelDef : CardDef :=
    { (creature "Platinum Test" ManaCost.empty #[.angel] 4 4) with
      staticAbilities := #[.cantLoseAndOpponentsCantWin] }
  let gAngel0 :=
    (addPermanent (quiet miniAfterDraw) angelDef me me).setLifeTotal me 0
  let angel := (gAngel0.battlefield.filter (·.name == "Platinum Test"))[0]!
  let gAngelPre := gAngel0.checkSBA
  let gAngelLost :=
    (gAngel0.createEffect (.losesAbilitiesUntilEot angel.id) (cause := some c1)).checkSBA
  let (gCmd0, cmdObj) :=
    ((quiet miniAfterDraw).setLifeTotal me 0).allocObject angelDef me .command (some me)
  let gCmdPre := gCmd0.checkSBA
  let gCmdLost :=
    (gCmd0.createEffect (.losesAbilitiesUntilEot cmdObj.id) (cause := some c1)).checkSBA
  let cantLoseWinOk :=
    !(gAngelPre.player me).lost &&
    gAngelPre.result.isNone &&
    (gAngelLost.player me).lost &&
    gAngelLost.result == some (.won opp) &&
    !(gCmdPre.player me).lost &&
    gCmdPre.result.isNone &&
    (gCmdLost.player me).lost &&
    gCmdLost.result == some (.won opp)
  -- 2. `unspentManaBecomesColorless`
  let horizonDef : CardDef :=
    { (creature "Horizon Test" ManaCost.empty #[.rogue] 3 3) with
      staticAbilities := #[.unspentManaBecomesColorless] }
  let gMana0 :=
    (addPermanent (quiet miniAfterDraw) horizonDef me me).addMana me (.colored .red) 1
  let horizon := (gMana0.battlefield.filter (·.name == "Horizon Test"))[0]!
  let gManaKept := gMana0.emptyManaPools
  let gManaLost :=
    (gMana0.createEffect (.losesAbilitiesUntilEot horizon.id) (cause := some c1)).emptyManaPools
  let unspentManaOk :=
    (gManaKept.player me).manaPool.colorless == 1 &&
    (gManaKept.player me).manaPool.total == 1 &&
    (gManaLost.player me).manaPool.isEmpty
  -- 3. `planeswalkersYouControlHave` (Layer 6 timestamp order + Layer 4 `isPlaneswalker`)
  let loyaltyGrantAb : ActivatedAbility :=
    { cost := CostSpec.ofItems #[.loyalty (.plus 1)]
      effect := {} }
  let pwDef : CardDef :=
    { name := "Test Planeswalker"
      types := #[.planeswalker]
      loyalty := some 4 }
  let healerDef : CardDef :=
    { name := "Way of Test"
      types := #[.enchantment]
      staticAbilities := #[.planeswalkersYouControlHave #[loyaltyGrantAb]] }
  let gPw0 := addPermanent (addPermanent (quiet miniAfterDraw) healerDef me me) pwDef me me
  let pw := (gPw0.battlefield.filter (·.name == "Test Planeswalker"))[0]!
  let gPwLost := gPw0.createEffect (.losesAbilitiesUntilEot pw.id) (cause := some c1)
  let gPwRe := addPermanent gPwLost healerDef me me
  let gPwFood := gPw0.createEffect (.onlyFoodArtifact pw.id) (cause := some c2)
  let pwGrantOk :=
    (gPw0.activatedAbilitiesOf (gPw0.object! pw.id)).size == 1 &&
    (gPwLost.activatedAbilitiesOf (gPwLost.object! pw.id)).isEmpty &&
    (gPwRe.activatedAbilitiesOf (gPwRe.object! pw.id)).size == 1 &&
    (gPwFood.activatedAbilitiesOf (gPwFood.object! pw.id)).isEmpty
  cantLoseWinOk &&
  allRulesEventsClassified gAngelLost &&
  unspentManaOk &&
  allRulesEventsClassified gManaKept &&
  allRulesEventsClassified gManaLost &&
  pwGrantOk &&
  allRulesEventsClassified gPwRe

#guard
  -- 4. `grantedManaAbilities` (`otherSubtypeHaveTapAddOneOf` + `grantCreaturesTapAddAnyColor`)
  let elfDef : CardDef := creature "Test Elf" ManaCost.empty #[.elf] 1 1
  let subtypeLordDef : CardDef :=
    { (creature "Elf Mana Lord" ManaCost.empty #[.advisor] 2 2) with
      staticAbilities := #[.otherSubtypeHaveTapAddOneOf #[.elf] #[.colored .green, .colored .blue]] }
  let chorusDef : CardDef :=
    { name := "Test Chorus"
      types := #[.enchantment]
      staticAbilities := #[.grantCreaturesTapAddAnyColor] }
  let gGr0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) subtypeLordDef me me)
        chorusDef me me)
      elfDef me me
  let elf := (gGr0.battlefield.filter (·.name == "Test Elf"))[0]!
  let gGrLost := gGr0.createEffect (.losesAbilitiesUntilEot elf.id) (cause := some c1)
  let gGrRe := addPermanent gGrLost subtypeLordDef me me
  let grantedManaOk :=
    (gGr0.grantedManaAbilities (gGr0.object! elf.id)).size == 5 &&
    (gGrLost.grantedManaAbilities (gGrLost.object! elf.id)).isEmpty &&
    (gGrLost.manaAbilitiesOf (gGrLost.object! elf.id)).isEmpty &&
    gGrRe.grantedManaAbilities (gGrRe.object! elf.id) == #[.colored .green, .colored .blue]
  -- 5. `intrinsicLandMana` / `landsCouldProduce` (`grantLandsTapAnyColor` + land ability loss)
  let mtnDef : CardDef := { name := "Test Mountain", types := #[.land], subtypes := #[.mountain] }
  let lanternDef : CardDef :=
    { name := "Test Lantern"
      types := #[.artifact]
      staticAbilities := #[.grantLandsTapAnyColor] }
  let gLd0 := addPermanent (addPermanent (quiet miniAfterDraw) lanternDef me me) mtnDef me me
  let mtn := (gLd0.battlefield.filter (·.name == "Test Mountain"))[0]!
  let lantern := (gLd0.battlefield.filter (·.name == "Test Lantern"))[0]!
  let gLanternLost := gLd0.createEffect (.losesAbilitiesUntilEot lantern.id) (cause := some c1)
  let gBothLost := gLanternLost.createEffect (.losesAbilitiesUntilEot mtn.id) (cause := some c2)
  let gMtnLost := gLd0.createEffect (.losesAbilitiesUntilEot mtn.id) (cause := some c1)
  let gMtnReLantern := addPermanent gMtnLost lanternDef me me
  let landManaOk :=
    (gLd0.intrinsicLandMana (gLd0.object! mtn.id)).size == 5 &&
    gLanternLost.intrinsicLandMana (gLanternLost.object! mtn.id) == #[.colored .red] &&
    (gBothLost.intrinsicLandMana (gBothLost.object! mtn.id)).isEmpty &&
    (gBothLost.landsCouldProduce #[gBothLost.object! mtn.id]).isEmpty &&
    (gMtnLost.intrinsicLandMana (gMtnLost.object! mtn.id)).isEmpty &&
    (gMtnLost.manaAbilityDefs (gMtnLost.object! mtn.id)).isEmpty &&
    (gMtnReLantern.intrinsicLandMana (gMtnReLantern.object! mtn.id)).size == 5 &&
    (gMtnReLantern.manaAbilityDefs (gMtnReLantern.object! mtn.id)).size == 1
  grantedManaOk &&
  allRulesEventsClassified gGrRe &&
  landManaOk &&
  allRulesEventsClassified gMtnReLantern

end Part1G16


/- Phase 9 isolation suite (CR 613.1a–b / 707 / 800.4a): Layer 1 copy and
Layer 2 control effects are purely derived from `g.activeEffects` without
mutating `GameObject.printed` / `GameObject.controller` or emitting secondary
`ObjectChange` or `.staticAbility` churn on creation or expiry. Copy-of-copy
reads Layer 1 `copiableValues`. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let giantDef : CardDef :=
    { creature "Phase9 Giant" ManaCost.empty #[.giant] 4 5 with
      staticAbilities := #[.creaturesYouControlHave #[Keyword.trample]] }
  let cloneDef : CardDef :=
    creature "Phase9 Clone" ManaCost.empty #[.shapeshifter] 0 0
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) bear opp opp)
        giantDef me me)
      cloneDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gt := (g0.battlefield.filter (·.name == "Phase9 Giant"))[0]!
  let cl := (g0.battlefield.filter (·.name == "Phase9 Clone"))[0]!
  let gCopy1 := (quiet g0).createEffect (.layered (.objects #[b.id]) (.copy (g0.copiableValues gt)) .untilEndOfTurn)
  let gCopy2 := gCopy1.createEffect (.layered (.objects #[cl.id]) (.copy (gCopy1.copiableValues (gCopy1.object! b.id))) .untilEndOfTurn)
  let noPrintedMutation :=
    (gCopy1.object! b.id).printed.name == "Event Bear" &&
    (gCopy2.object! cl.id).printed.name == "Phase9 Clone"
  let copyValuesOk :=
    gCopy1.name (gCopy1.object! b.id) == "Phase9 Giant" &&
    gCopy1.power (gCopy1.object! b.id) == 4 &&
    gCopy1.toughness (gCopy1.object! b.id) == 5 &&
    gCopy2.name (gCopy2.object! cl.id) == "Phase9 Giant" &&
    gCopy2.hasTrample (gCopy2.object! cl.id)
  let gRevert := (quiet gCopy2).clearEOT
  let copyRevertClean :=
    gRevert.name (gRevert.object! b.id) == "Event Bear" &&
    gRevert.name (gRevert.object! cl.id) == "Phase9 Clone"
  let gCtrl := (quiet g0).changeControl b me (untilEot := true)
  let gCtrlEnd := (quiet gCtrl).clearEOT
  let layer2PureOk :=
    (gCtrl.object! b.id).controller == some opp &&
    gCtrl.controllerOf (gCtrl.object! b.id) == some me &&
    gCtrlEnd.controllerOf (gCtrlEnd.object! b.id) == some opp
  noPrintedMutation && copyValuesOk && copyRevertClean && layer2PureOk

/- Phase 9 isolation suite (CR 613.3 / 702.73a / 205.3d): Changeling applies
first in Layer 4 as a CDA so a later Layer 4 subtype-replacing effect overwrites
all creature subtypes, and losing `.creature` in Layer 4 strips creature subtypes. -/
#guard
  let changelingDef : CardDef :=
    { creature "Phase9 Changeling" ManaCost.empty #[.shapeshifter] 2 2 with
      keywords := #[Keyword.changeling] }
  let g0 := addPermanent (quiet miniAfterDraw) changelingDef me me
  let ch := (g0.battlefield.filter (·.name == "Phase9 Changeling"))[0]!
  let cdaOk :=
    g0.hasSubtype ch .bear &&
    g0.hasSubtype ch .elf &&
    g0.hasSubtype ch .construct &&
    (g0.snapshot ch).subtypes.contains .bear &&
    (g0.snapshot ch).changeling
  let gOverwrite := g0.createEffect (.replacedCreatureTypesUntilEot ch.id #[.construct, .hero])
  let ch1 := gOverwrite.object! ch.id
  let overwriteOk :=
    gOverwrite.subtypes ch1 == #[.construct, .hero] &&
    !gOverwrite.hasSubtype ch1 .bear &&
    !gOverwrite.hasSubtype ch1 .elf
  let gNonCreature := g0.createEffect (.notACreature ch.id)
  let ch2 := gNonCreature.object! ch.id
  let lostCreatureSubtypesOk :=
    !gNonCreature.isCreature ch2 &&
    (gNonCreature.subtypes ch2).isEmpty
  cdaOk && overwriteOk && lostCreatureSubtypesOk

/- Phase 9 isolation suite (CR 613.7a / 613.7e):
1. A static ability granted by an effect has timestamp
   `max(objectEntryTimestamp, grantingEffectTimestamp)` (CR 613.7a).
2. Reattaching an Equipment updates its attachment timestamp (CR 613.7e) so its
   ability grant overrides an earlier `.losesAbilitiesUntilEot` on the host. -/
#guard
  let kiteDef : CardDef :=
    { name := "Phase9 Kitesail"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedCreatureHasKeywords #[Keyword.flying]] }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) bear me me)
        hero me me)
      kiteDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let kite := (g0.battlefield.filter (·.name == "Phase9 Kitesail"))[0]!
  let handCount : Int := Int.ofNat (g0.player me).hand.size
  -- CR 613.7a: setBasePT (9, 9) -> grantedStatic powerEqualCardsInHand -> setBasePT (7, 7)
  let g1 := g0.createEffect (.setBasePTUntilEot b.id (9, 9))
  let g2 := g1.createEffect (.grantedStatic b.id .powerEqualCardsInHand)
  let g3 := g2.createEffect (.setBasePTUntilEot b.id (7, 7))
  let grantedTsOk :=
    g1.power (g1.object! b.id) == 9 &&
    g2.power (g2.object! b.id) == handCount &&
    g2.toughness (g2.object! b.id) == 9 &&
    g3.power (g3.object! b.id) == 7 &&
    g3.toughness (g3.object! b.id) == 7
  -- CR 613.7e: attach Kitesail to Bear -> Bear loses abilities -> reattach to Hero then Bear
  let gEq1 := g0.attachSourceTo kite b
  let gEqLost := gEq1.createEffect (.losesAbilitiesUntilEot b.id)
  let gEqOther := gEqLost.attachSourceTo (gEqLost.object! kite.id) (gEqLost.object! h.id)
  let gEqRe := gEqOther.attachSourceTo (gEqOther.object! kite.id) (gEqOther.object! b.id)
  let reattachTsOk :=
    gEq1.hasFlying (gEq1.object! b.id) &&
    !gEqLost.hasFlying (gEqLost.object! b.id) &&
    gEqRe.hasFlying (gEqRe.object! b.id)
  grantedTsOk && reattachTsOk

/- Phase 9 isolation suite (CR 613.8): Dependency ordering overrides timestamp
order across Layer 2 (controller-scoped control change), Layer 3 (chained text
changes), Layer 5 (subtype-scoped color grant vs text change), and Layer 6
(`ObjectScope.creaturesWithout` ability grant vs `AbilityRemoval.all`). -/
#guard
  let opp : PlayerId := ⟨1⟩
  let flyerDef : CardDef :=
    { creature "Phase9 Flyer" ManaCost.empty #[.bird] 2 2 with
      keywords := #[Keyword.flying] }
  let g0 :=
    addPermanent
      (addPermanent (quiet miniAfterDraw) bear opp opp)
      flyerDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let fl := (g0.battlefield.filter (·.name == "Phase9 Flyer"))[0]!
  -- Layer 2: earlier `.creaturesControlledBy me -> opp` waits for later `.objects #[b] -> me`
  let gL2 :=
    (g0.createEffect (.layered (.creaturesControlledBy me) (.control opp) .untilEndOfTurn)).createEffect
      (.layered (.objects #[b.id]) (.control me) .untilEndOfTurn)
  let l2DepOk := gL2.controllerOf (gL2.object! b.id) == some opp
  -- Layer 5: earlier `.permanentsOfSubtype me .bear` color-add + later `.additionalSubtype`
  let gL5 :=
    (g0.createEffect
      (.layered (.permanentsOfSubtype me .bear) (.colors .add (ColorSet.singleton .green)) .untilEndOfTurn)).createEffect
      (.additionalSubtype fl.id .bear)
  let l5DepOk := (gL5.colors (gL5.object! fl.id)).contains .green
  -- Layer 6: earlier `.creaturesWithout flying -> vigilance` waits for later `losesAbilitiesUntilEot`
  let gL6 :=
    (g0.createEffect
      (.layered (.creaturesWithout #[Keyword.flying])
        (.abilities { keywords := #[Keyword.vigilance] } .none) .untilEndOfTurn)).createEffect
      (.losesAbilitiesUntilEot fl.id)
  let flAfter := gL6.object! fl.id
  let l6DepOk := !gL6.hasFlying flAfter && gL6.hasVigilance flAfter
  l2DepOk && l5DepOk && l6DepOk

/- Phase 9 isolation suite (CR 613.4b–d):
1. Layer 7b timestamp order across `setBasePTUntilEot`, an attached
   `.fra .enchantedIsConstruct55` Aura (5/5), and `cardsInHandPowerUntilEot`.
2. Layer 7c (`pumpPerArtifactUntilEot` and +1/+1 counters) applies after 7b
   regardless of timestamp, and Layer 7d (`ptSwitch`) applies after 7b and 7c. -/
#guard
  let baubleDef : CardDef := { name := "Phase9 Bauble", types := #[.artifact] }
  let constructAuraDef : CardDef := {
    name := "Phase9 Construct Aura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedIsConstruct55]
  }
  let g0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me) baubleDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let handCount : Int := Int.ofNat (g0.player me).hand.size
  -- 7b timestamp order: (8, 4) -> attached Construct 5/5 Aura -> handSize -> (3, 6)
  let g7b1 := g0.createEffect (.setBasePTUntilEot b.id (8, 4))
  let g7b2a := addPermanent g7b1 constructAuraDef me me
  let auraObj := (g7b2a.battlefield.filter (·.name == "Phase9 Construct Aura"))[0]!
  let g7b2 := g7b2a.record (GameEvent.attached g7b2a.turnNumber (g7b2a.snapshot auraObj) b.id (cause := .gameRule .spellCast))
  let g7b3 := g7b2.createEffect (.cardsInHandPowerUntilEot b.id)
  let g7b4 := g7b3.createEffect (.setBasePTUntilEot b.id (3, 6))
  let order7bOk :=
    (g7b1.power (g7b1.object! b.id), g7b1.toughness (g7b1.object! b.id)) == (8, 4) &&
    (g7b2.power (g7b2.object! b.id), g7b2.toughness (g7b2.object! b.id)) == (5, 5) &&
    (g7b3.power (g7b3.object! b.id), g7b3.toughness (g7b3.object! b.id)) == (handCount, 5) &&
    (g7b4.power (g7b4.object! b.id), g7b4.toughness (g7b4.object! b.id)) == (3, 6)
  -- 7c (`pumpPerArtifactUntilEot` + +1/+1 counter) created BEFORE 7b `(3, 6)` + 7d `ptSwitch`:
  -- 1 artifact (`Phase9 Bauble`) => +1/+1, +1/+1 counter => +1/+1, so (3+2, 6+2) = (5, 8), switched => (8, 5).
  let gSublayers :=
    (((g0.createEffect (.pumpPerArtifactUntilEot b.id)).addPlusOnePlusOneTo b 1).createEffect
      (.layered (.objects #[b.id]) .ptSwitch .untilEndOfTurn)).createEffect
      (.setBasePTUntilEot b.id (3, 6))
  let sublayersOk :=
    (gSublayers.power (gSublayers.object! b.id), gSublayers.toughness (gSublayers.object! b.id)) == (8, 5)
  order7bOk && sublayersOk

/- Phase 9 isolation suite (CR 302.6): A land played this turn enters with
`status.summoningSick = true`, can tap for mana while noncreature, becomes
summoning-sick (unable to activate `{T}` mana abilities or attack) if animated
into a creature on the same turn without haste, can act when granted haste, and
a creature whose controller changes mid-turn without haste becomes summoning-sick. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let forestDef : CardDef :=
    { name := "Phase9 Forest", types := #[.land], subtypes := #[.forest], supertypes := #[.basic] }
  let (g0, fObj) := (quiet miniAfterDraw).allocObject forestDef me (.hand me) none
  let gPlayed :=
    match g0.playLand me fObj.id with
    | .ok g' => g'
    | .error _ => g0
  let land := (gPlayed.battlefield.filter (·.name == "Phase9 Forest"))[0]!
  let noncreatureLandOk :=
    land.status.summoningSick &&
    !gPlayed.hasSummoningSickness land &&
    (gPlayed.manaSources me).any (fun (s, _) => s.id == land.id)
  let gAnim := gPlayed.createEffect (.additionalCreature land.id (untilEot := true))
  let animLand := gAnim.object! land.id
  let animatedSickOk :=
    gAnim.isCreature animLand &&
    gAnim.hasSummoningSickness animLand &&
    !(gAnim.manaSources me).any (fun (s, _) => s.id == land.id)
  let gHaste := gAnim.createEffect (.keywordsUntilEot land.id #[Keyword.haste])
  let hasteLand := gHaste.object! land.id
  let hasteOk :=
    !gHaste.hasSummoningSickness hasteLand &&
    (gHaste.manaSources me).any (fun (s, _) => s.id == land.id)
  -- Creature controlled since start of turn (`summoningSick := false`) changing control mid-turn
  let gCreature0 := addPermanent (quiet miniAfterDraw) bear opp opp
  let b0 := (gCreature0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gCreatureReady := gCreature0
  let gStolen := gCreatureReady.changeControl (gCreatureReady.object! b0.id) me (untilEot := true)
  let controlSickOk :=
    !gCreatureReady.hasSummoningSickness (gCreatureReady.object! b0.id) &&
    gStolen.hasSummoningSickness (gStolen.object! b0.id)
  noncreatureLandOk && animatedSickOk && hasteOk && controlSickOk

/- Phase 9 isolation suite (CR 110.2 / 707.2 / 708.2 / 702.37e):
1. `initialControllerOf` starts from `defaultController` while that player is in
   the game, ignoring stale raw `o.controller` mutations (`none` or another
   player), and falls back cleanly when `defaultController` has left the game.
2. Layer 1 `copiableValues` includes Layer 1b face-down masking: copying a
   face-down permanent produces a nameless colorless 2/2 creature with no
   abilities, while `unmaskedCopiableValues` still exposes the original
   face-down permanent's morph cost. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let morphDef : CardDef :=
    { creature "Phase9 Morph Angel" { symbols := #[.colored .white, .colored .white] } #[.angel] 5 5 with
      keywords := #[Keyword.flying, .morph (CostSpec.ofGeneric 3)] }
  let cloneDef : CardDef := creature "Phase9 Copy" ManaCost.empty #[.shapeshifter] 0 0
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) bear opp opp)
        morphDef me me)
      cloneDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let m := (g0.battlefield.filter (·.name == "Phase9 Morph Angel"))[0]!
  let cl := (g0.battlefield.filter (·.name == "Phase9 Copy"))[0]!
  -- Divergent `o.controller` fixture does not override living `defaultController`
  let gRawNone := g0.change (.materializeObject { b with controller := none } none)
  let gRawMe := g0.change (.materializeObject { b with controller := some me } none)
  let gOppLost := gRawNone.record (GameEvent.playerLost gRawNone.turnNumber opp .conceded)
  let gOppLeft := gOppLost.record (GameEvent.playerLeftGame gOppLost.turnNumber opp)
  let initCtrlOk :=
    gRawNone.controllerOf (gRawNone.object! b.id) == some opp &&
    gRawMe.controllerOf (gRawMe.object! b.id) == some opp &&
    gOppLost.controllerOf (gOppLost.object! b.id) == some opp &&
    gOppLeft.controllerOf (gOppLeft.object! b.id) == none
  -- Face-down permanent copied via `becomeCopyOf` and `createToken` (`copiableValues`)
  let gFd := setFaceDown g0 m.id true
  let gCopied := gFd.createEffect (.layered (.objects #[cl.id]) (.copy (gFd.copiableValues (gFd.object! m.id))) .untilEndOfTurn)
  let (gTok, tok) := gCopied.createToken me (gCopied.copiableValues (gCopied.object! m.id))
  let clAfter := gTok.object! cl.id
  let tokAfter := gTok.object! tok.id
  let mAfter := gTok.object! m.id
  let faceDownCopyOk :=
    !clAfter.status.faceDown &&
    gTok.name clAfter == "" &&
    gTok.power clAfter == 2 &&
    gTok.toughness clAfter == 2 &&
    gTok.colors clAfter == ColorSet.empty &&
    !gTok.hasFlying clAfter &&
    (gTok.activatedAbilitiesOf clAfter).isEmpty &&
    !tokAfter.status.faceDown &&
    gTok.name tokAfter == "" &&
    gTok.power tokAfter == 2 &&
    gTok.toughness tokAfter == 2 &&
    !gTok.hasFlying tokAfter &&
    (gTok.activatedAbilitiesOf tokAfter).isEmpty &&
    (gTok.activatedAbilitiesOf mAfter).size == 1
  initCtrlOk && faceDownCopyOk

/- Phase 9 isolation suite (CR 302.6 edge cases & evaluated battlefield helpers):
1. A no-op `changeControl` on a creature you already controlled since your turn
   began does not cause summoning sickness, nor does expiring a redundant
   control effect while another still gives you control.
2. A scoped `.creaturesControlledBy` control effect causes summoning sickness on
   the turn control changes and clears once the new controller's next turn begins.
3. Noncreature tokens (`createTreasureTokens`) and flickered lands/artifacts
   (`flickerPermanents`) become summoning-sick if animated on the same turn.
4. `chooseCreatureTypeFor`, `returnCreaturesNotOfType`, and
   `chooseCreaturesDestroyRest` evaluate Layer 4 types and subtypes. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let relicDef : CardDef := { name := "Phase9 Relic", types := #[.artifact] }
  let landDef : CardDef :=
    { name := "Phase9 Wastes", types := #[.land] }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (quiet miniAfterDraw) bear me me)
          hero opp opp)
        relicDef me me)
      landDef me me
  let bMe := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let hOpp := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let relic := (g0.battlefield.filter (·.name == "Phase9 Relic"))[0]!
  let land := (g0.battlefield.filter (·.name == "Phase9 Wastes"))[0]!
  -- 1a. No-op control effect on `me`'s own creature
  let gNoop := g0.changeControl bMe me (untilEot := true)
  let noopOk := !gNoop.hasSummoningSickness (gNoop.object! bMe.id)
  -- 1b. Redundant control effect expiring on `me`'s next turn while permanent control stays active
  let gPermSteal :=
    (g0.changeControl hOpp me).startNextTurn.startNextTurn
  let gRedundant := gPermSteal.changeControl (gPermSteal.object! hOpp.id) me (untilEot := true)
  let gRedundantExp := gRedundant.clearEOT
  let redundantOk :=
    !gPermSteal.hasSummoningSickness (gPermSteal.object! hOpp.id) &&
    !gRedundant.hasSummoningSickness (gRedundant.object! hOpp.id) &&
    gRedundantExp.controllerOf (gRedundantExp.object! hOpp.id) == some me &&
    !gRedundantExp.hasSummoningSickness (gRedundantExp.object! hOpp.id)
  -- 2. Scoped `.creaturesControlledBy opp -> .control me` effect & `.untilNextTurnOf` return through untap (CR 302.6)
  let gScoped :=
    g0.createEffect (.layered (.creaturesControlledBy opp) (.control me) .indefinite)
  let gScopedNext := gScoped.startNextTurn.startNextTurn
  let gUntilNextReturn :=
    (g0.createEffect (.layered (.objects #[bMe.id]) (.control opp) (.untilNextTurnOf me))).startNextTurnAndBegin.startNextTurnAndBegin
  let scopedOk :=
    gScoped.controllerOf (gScoped.object! hOpp.id) == some me &&
    gScoped.hasSummoningSickness (gScoped.object! hOpp.id) &&
    gScopedNext.controllerOf (gScopedNext.object! hOpp.id) == some me &&
    !gScopedNext.hasSummoningSickness (gScopedNext.object! hOpp.id) &&
    gUntilNextReturn.step == .upkeep &&
    gUntilNextReturn.controllerOf (gUntilNextReturn.object! bMe.id) == some me &&
    (gUntilNextReturn.object! bMe.id).status.summoningSick &&
    gUntilNextReturn.hasSummoningSickness (gUntilNextReturn.object! bMe.id)
  -- 3. Treasure token & flickered land animated on the same turn
  let gTr := g0.createTreasureTokens me 1
  let tr := (gTr.battlefield.filter (·.name == "Treasure"))[0]!
  let gTrAnim := gTr.createEffect (.additionalCreature tr.id (untilEot := true))
  let gFlicker := g0.flickerPermanents #[land.id] (logText := "flickers") (tapped := false)
  let flickLand := (gFlicker.battlefield.filter (·.name == "Phase9 Wastes"))[0]!
  let gFlickAnim := gFlicker.createEffect (.additionalCreature flickLand.id (untilEot := true))
  let noncreatureArrivalOk :=
    !gTr.hasSummoningSickness tr &&
    gTrAnim.hasSummoningSickness (gTrAnim.object! tr.id) &&
    !gFlicker.hasSummoningSickness flickLand &&
    gFlickAnim.hasSummoningSickness (gFlickAnim.object! flickLand.id)
  -- 4. Evaluated Layer 4 types/subtypes in battlefield helpers
  let gTyped :=
    ((gTrAnim.createEffect (.replacedCreatureTypesUntilEot bMe.id #[.elf])).createEffect
      (.additionalCreature relic.id (untilEot := true))).createEffect
      (.notACreature hOpp.id)
  let chosenTypeOk := gTyped.chooseCreatureTypeFor me == .elf
  let gBounced := gTyped.returnCreaturesNotOfType .elf
  let bounceOk :=
    (gBounced.findObject? bMe.id).any (·.isOnBattlefield) &&
    (gBounced.findObject? hOpp.id).any (·.isOnBattlefield) &&
    !(gBounced.findObject? relic.id).any (·.isOnBattlefield)
  let gDestroyedPrompt :=
    gTyped.applyAbilityEffect me mountDoom.activatedAbilities[2]!.effect #[] none
  let gDestroyed := mustApply gDestroyedPrompt me (.choosePermanents #[bMe.id])
  let destroyOk :=
    (gDestroyed.findObject? bMe.id).any (·.isOnBattlefield) &&
    (gDestroyed.findObject? hOpp.id).any (·.isOnBattlefield) &&
    !(gDestroyed.findObject? relic.id).any (·.isOnBattlefield)
  noopOk && redundantOk && scopedOk && noncreatureArrivalOk &&
    chosenTypeOk && bounceOk && destroyOk

/- Phase 9 isolation suite (CR 514.2 / CR 800.4a / CR 800.4c on non-singleton
Layer 2 control effects):
1. `clearEOT` ends `.untilEndOfTurn` and `.untilEndOfNextTurnOf` Layer 2
   control effects across `.creaturesControlledBy`, `.permanentsOfSubtype`,
   `.creaturesWithout`, and multi-id `.objects`, reverting control (and exiling
   under CR 800.4c when the default controller has left the game).
2. `playerLeavesGame` ends scoped Layer 2 control effects via the same
   per-permanent CR 800.4c check: exiling when the default controller already
   left, and keeping the permanent on the battlefield when another scoped
   control effect still gives a living player control. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3p :=
    match Start.start { seats := #[{ name := "P0", deck := testRedDeck },
                                   { name := "P1", deck := testRedDeck },
                                   { name := "P2", deck := testRedDeck }],
                        startingPlayer := some 0, seed := 7 } with
    | .ok g => quiet (keepOpeningHands g 16)
    | .error e => panic! e
  -- 1. Cleanup expires scoped & multi-id `.untilEndOfTurn` and `.untilEndOfNextTurnOf` control effects
  let g0 :=
    addPermanent
      (addPermanent (quiet miniAfterDraw) bear me me)
      hero me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let gScopedEot :=
    g0.createEffect (.layered (.creaturesControlledBy me) (.control opp) .untilEndOfTurn)
  let gScopedClean := gScopedEot.clearEOT
  let gWithoutEot :=
    g0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control opp) .untilEndOfTurn)
  let gWithoutClean := gWithoutEot.clearEOT
  let gMultiEot :=
    g0.createEffect (.layered (.objects #[b.id, h.id]) (.control opp) .untilEndOfTurn)
  let gMultiClean := gMultiEot.clearEOT
  let gNextTurnEnd :=
    g0.createEffect (.layered (.permanentsOfSubtype me .bear) (.control opp) (.untilEndOfNextTurnOf opp))
  let gNextTurnEndAfter1 := gNextTurnEnd.clearEOT
  let gNextTurnEndOpp := gNextTurnEndAfter1.startNextTurn
  let gNextTurnEndAfter2 := gNextTurnEndOpp.clearEOT
  let cleanupScopedOk :=
    gScopedEot.controllerOf (gScopedEot.object! b.id) == some opp &&
    gScopedClean.controllerOf (gScopedClean.object! b.id) == some me &&
    gScopedClean.activeEffects.isEmpty &&
    gWithoutEot.controllerOf (gWithoutEot.object! b.id) == some opp &&
    gWithoutClean.controllerOf (gWithoutClean.object! b.id) == some me &&
    gWithoutClean.activeEffects.isEmpty &&
    gMultiEot.controllerOf (gMultiEot.object! b.id) == some opp &&
    gMultiEot.controllerOf (gMultiEot.object! h.id) == some opp &&
    gMultiClean.controllerOf (gMultiClean.object! b.id) == some me &&
    gMultiClean.controllerOf (gMultiClean.object! h.id) == some me &&
    gNextTurnEndAfter1.controllerOf (gNextTurnEndAfter1.object! b.id) == some opp &&
    gNextTurnEndAfter2.controllerOf (gNextTurnEndAfter2.object! b.id) == some me
  -- 2a. Scoped control effect ending when leaving player leaves exiles permanent whose defaultController already left
  let gBribe := addPermanent g3p bear p2 p0
  let bb := (gBribe.battlefield.filter (·.name == "Event Bear"))[0]!
  let gScopedSteal :=
    gBribe.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
  let gP0Left := gScopedSteal.playerLeavesGame p0
  let gP1Left := gP0Left.playerLeavesGame p1
  let scopedLeaveExileOk :=
    gP0Left.controllerOf (gP0Left.object! bb.id) == some p1 &&
    !gP1Left.battlefield.any (·.name == "Event Bear") &&
    gP1Left.objects.any (fun o => o.name == "Event Bear" && o.zone == .exile)
  -- 2b. Singleton control effect ending while a scoped control effect still gives living `p2` control keeps permanent
  let gBoth :=
    (gBribe.createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p2) .indefinite)).changeControl bb p1
  let gBothP0Left := gBoth.playerLeavesGame p0
  let gBothP1Left := gBothP0Left.playerLeavesGame p1
  let bbSurv := (gBothP1Left.battlefield.filter (·.name == "Event Bear"))[0]?
  let scopedOthersRemainOk :=
    gBothP0Left.controllerOf (gBothP0Left.object! bb.id) == some p1 &&
    bbSurv.isSome &&
    gBothP1Left.controllerOf bbSurv.get! == some p2
  -- 3. CR 800.4m: `.untilEndOfNextTurnOf p1` control effect expires when left player `p1`'s turn would have begun
  let g3pOwn := addPermanent g3p bear p0 p0
  let bOwn := (g3pOwn.battlefield.filter (·.name == "Event Bear"))[0]!
  let gUntilP1End :=
    (g3pOwn.createEffect
      (.layered (.objects #[bOwn.id]) (.control p2) (.untilEndOfNextTurnOf p1))).playerLeavesGame p1
  let gSkippedP1 := gUntilP1End.startNextTurn
  let leftPlayerNextTurnEndOk :=
    gUntilP1End.controllerOf (gUntilP1End.object! bOwn.id) == some p2 &&
    gSkippedP1.activePlayer == p2 &&
    gSkippedP1.controllerOf (gSkippedP1.object! bOwn.id) == some p0
  g3p.players.size == 3 && cleanupScopedOk && scopedLeaveExileOk &&
    scopedOthersRemainOk && leftPlayerNextTurnEndOk

/- Phase 9 isolation suite (peer static preservation when skipping timestamps,
CR 611.2a vs CR 611.2b phasing durations, and CR 202.2 / 612.2 Layer 3 text
substitutions vs mana-derived colors):
1. `evalLayer6Aux` preserves printed and Layer-6-granted static abilities on
   peer permanents when `needStaticsTs == false` and `hasCwStaticEff == true`,
   while suppressing phased-out peers (CR 613.1f / 702.26b).
2. `EffectDuration.untilSourceLeaves` (CR 611.2a / 702.26d) keeps `"until ~
   leaves the battlefield"` copy and control effects active while the source is
   phased out and expires them when the source leaves `.battlefield`, whereas
   `EffectDuration.whileSourceOnBattlefield` (CR 611.2b / 702.26f) suspends
   `"for as long as ~ remains on the battlefield"` effects while phased out.
3. Layer 3 `.replaceColorWord` rewrites color words in rules-text abilities
   (protection, cast-color triggers, target filters) without altering colors
   derived from `manaCost` or `colorIndicator` (CR 202.2 / 612.1 / 612.2). -/
#guard
  let opp : PlayerId := ⟨1⟩
  -- 1. Peer static abilities preserved under `hasCwStaticEff && !needStaticsTs`
  let lordCard : CardDef :=
    { creature "Phase9 Trample Lord" ManaCost.empty #[.beast] 3 3 with
      staticAbilities := #[.creaturesYouControlHave #[Keyword.trample]] }
  let gPeer0 :=
    addPermanent
      (addPermanent (quiet miniAfterDraw) lordCard me me)
      bear me me
  let lord := (gPeer0.battlefield.filter (·.name == "Phase9 Trample Lord"))[0]!
  let peerBear := (gPeer0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gCw :=
    gPeer0.createEffect
      (.layered (.creaturesWithout #[Keyword.flying])
        (.abilities { staticAbilities := #[.noMaximumHandSize] } .none) .untilEndOfTurn)
  let gCwPhased := gCw.phaseOut (gCw.object! lord.id)
  let gGrantPeer :=
    ((addPermanent (addPermanent (quiet miniAfterDraw) hero me me) bear me me).createEffect
      (.layered (.objects #[(addPermanent (addPermanent (quiet miniAfterDraw) hero me me) bear me me |>.battlefield.filter (·.name == "Event Hero"))[0]!.id])
        (.abilities { staticAbilities := #[.creaturesYouControlHave #[Keyword.trample]] } .none) .untilEndOfTurn)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying])
        (.abilities { staticAbilities := #[.noMaximumHandSize] } .none) .untilEndOfTurn)
  let grantBear := (gGrantPeer.battlefield.filter (·.name == "Event Bear"))[0]!
  let peerStaticsOk :=
    gCw.hasTrample (gCw.object! peerBear.id) &&
    (gCw.staticAbilities (gCw.object! lord.id)).contains (.creaturesYouControlHave #[Keyword.trample]) &&
    (gCw.staticAbilities (gCw.object! lord.id)).contains .noMaximumHandSize &&
    !gCwPhased.hasTrample (gCwPhased.object! peerBear.id) &&
    gGrantPeer.hasTrample grantBear
  -- 2. `untilSourceLeaves` vs `whileSourceOnBattlefield` across phasing
  let invCard : CardDef :=
    { name := "Phase9 Secret Invasion", manaCost := ManaCost.empty, types := #[.enchantment] }
  let gPh0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) bear me me)
        hero opp opp)
      invCard me me
  let host := (gPh0.battlefield.filter (·.name == "Event Bear"))[0]!
  let copied := (gPh0.battlefield.filter (·.name == "Event Hero"))[0]!
  let inv := (gPh0.battlefield.filter (·.name == "Phase9 Secret Invasion"))[0]!
  let gUntil :=
    (gPh0.createEffect (.layered (.objects #[host.id]) (.copy (gPh0.copiableValues copied)) (.untilSourceLeaves inv.id))).changeControl
      host opp (untilSourceLeaves := some inv.id)
  let gUntilPhased := gUntil.phaseOut (gUntil.object! inv.id)
  let gUntilLeft := gUntilPhased.moveToOwnerGraveyard (gUntilPhased.object! inv.id) "leaves"
  let gWhile :=
    (gPh0.createEffect (.controlWhileSource host.id opp inv.id)).createEffect
      (.hexproofWhileSource host.id inv.id)
  let gWhilePhased := gWhile.phaseOut (gWhile.object! inv.id)
  let phasingDurationOk :=
    (gUntilPhased.object! inv.id).status.phasedOut &&
    gUntilPhased.name (gUntilPhased.object! host.id) == "Event Hero" &&
    gUntilPhased.controllerOf (gUntilPhased.object! host.id) == some opp &&
    gUntilLeft.name (gUntilLeft.object! host.id) == "Event Bear" &&
    gUntilLeft.controllerOf (gUntilLeft.object! host.id) == some me &&
    gWhile.controllerOf (gWhile.object! host.id) == some opp &&
    gWhile.hasHexproof (gWhile.object! host.id) &&
    gWhilePhased.controllerOf (gWhilePhased.object! host.id) == some me &&
    !gWhilePhased.hasHexproof (gWhilePhased.object! host.id)
  -- 3. Layer 3 text substitutions vs mana-cost/color-indicator colors
  let blueMage : CardDef :=
    { bear with
      name := "Phase9 Blue Mage"
      manaCost := { symbols := #[.colored .blue] }
      keywords := #[.protection (.color (.literal .blue))]
      triggeredAbilities := #[.onCastColorScry .blue 2] }
  let redGoblin : CardDef :=
    { bear with name := "Phase9 Red Goblin", manaCost := { symbols := #[.colored .red] } }
  let blueMerfolk : CardDef :=
    { bear with name := "Phase9 Blue Merfolk", manaCost := { symbols := #[.colored .blue] } }
  let whiteKnight : CardDef :=
    { bear with name := "Phase9 White Knight", manaCost := { symbols := #[.colored .white] } }
  let critCard : CardDef :=
    { name := "Phase9 Criticism"
      manaCost := { symbols := #[.colored .black] }
      types := #[.instant]
      spellAbility := some { effect := .terminalCriticism }}
  let gTxt0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent (quiet miniAfterDraw) blueMage me me)
            redGoblin opp opp)
          blueMerfolk opp opp)
        whiteKnight opp opp)
      critCard me (.hand me)
  let u := (gTxt0.battlefield.filter (·.name == "Phase9 Blue Mage"))[0]!
  let rSrc := (gTxt0.battlefield.filter (·.name == "Phase9 Red Goblin"))[0]!
  let bSrc := (gTxt0.battlefield.filter (·.name == "Phase9 Blue Merfolk"))[0]!
  let wSrc := (gTxt0.battlefield.filter (·.name == "Phase9 White Knight"))[0]!
  let crit := (gTxt0.handObjects me |>.filter (·.name == "Phase9 Criticism"))[0]!
  let gTxt :=
    (gTxt0.createEffect
      (.layered (.objects #[u.id]) (.text (.replaceColorWord .blue .red)) .untilEndOfTurn)).createEffect
      (.layered (.objects #[crit.id]) (.text (.replaceColorWord .blue .white)) .untilEndOfTurn)
  let critTargets := gTxt.legalSpellTargets me (gTxt.object! crit.id)
  let textColorOk :=
    gTxt.colors (gTxt.object! u.id) == ColorSet.singleton .blue &&
    gTxt.protectedFrom (gTxt.object! u.id) (gTxt.object! rSrc.id) &&
    !gTxt.protectedFrom (gTxt.object! u.id) (gTxt.object! bSrc.id) &&
    gTxt.triggeredAbilities (gTxt.object! u.id) == #[.onCastColorScry .red 2] &&
    gTxt.colors (gTxt.object! crit.id) == ColorSet.singleton .black &&
    critTargets.contains (.permanent wSrc.id) &&
    critTargets.contains (.permanent rSrc.id) &&
    !critTargets.contains (.permanent bSrc.id)
  peerStaticsOk && phasingDurationOk && textColorOk

/- Phase 9 isolation suite (summoning sickness across phasing and arrival zone
continuity, plus `post.snapshot` in `.creatureYouControlDealtDamage` and
`.creatureYouControlTapped`):
1. Phasing a creature out and back in preserves `status.summoningSick` (CR
   302.6 / 702.26d), and `hasSummoningSickness` tracks `o`'s zone across arrival
   rather than pinning `oAt.zone` to `.battlefield` before `o` entered.
2. `matchTriggers` (`.creatureYouControlDealtDamage`) and `becomeTapped`
   (`.creatureYouControlTapped`) build event objects via `snapshot`, so creatures
   controlled via Layer 2 effects and noncreatures animated in Layer 4 queue the
   triggers for their evaluated controller. -/
#guard
  let opp : PlayerId := ⟨1⟩
  -- 1. Summoning sickness across phasing & arrival zone continuity
  let (gHand, handBear) := miniAfterDraw.allocObject bear me (.hand me) none
  let (gArr, arrId) := gHand.putOntoBattlefield handBear.id me
  let gPhOut := gArr.phaseOut (gArr.object! arrId)
  let gPhIn := gPhOut.phaseIn (gPhOut.object! arrId)
  let gOppTurn := gArr.startNextTurn
  let gNextMyTurn := gOppTurn.startNextTurn
  let (gGobHand, handGob) := miniAfterDraw.allocObject ragingGoblin me (.hand me) none
  let (gGobArr, gobId) := gGobHand.putOntoBattlefield handGob.id me
  let gGobStripped :=
    gGobArr.createEffect (.layered (.objects #[gobId]) (.abilities {} .all) .untilEndOfTurn)
  let gPreExisting := addPermanent miniAfterDraw hero me me
  let preHero := (gPreExisting.battlefield.filter (·.name == "Event Hero"))[0]!
  let gPrePhIn := (gPreExisting.phaseOut preHero).phaseIn ((gPreExisting.phaseOut preHero).object! preHero.id)
  let phaseSickOk :=
    (gPhIn.object! arrId).status.summoningSick &&
    gPhIn.hasSummoningSickness (gPhIn.object! arrId) &&
    (gOppTurn.object! arrId).status.summoningSick &&
    gOppTurn.hasSummoningSickness (gOppTurn.object! arrId) &&
    !(gNextMyTurn.object! arrId).status.summoningSick &&
    !gNextMyTurn.hasSummoningSickness (gNextMyTurn.object! arrId) &&
    !gGobArr.hasSummoningSickness (gGobArr.object! gobId) &&
    gGobStripped.hasSummoningSickness (gGobStripped.object! gobId) &&
    !gPrePhIn.hasSummoningSickness (gPrePhIn.object! preHero.id)
  -- 2. `.creatureYouControlDealtDamage` and `.creatureYouControlTapped` with Layer 2 & Layer 4
  let dmgWatchAb : TriggeredAbility := TriggeredAbility.watchSheHulkRedirectOnce
  let tapWatchAb : TriggeredAbility := TriggeredAbility.watchFirstTapUntap
  let watcherDef : CardDef :=
    { name := "Phase9 Damage Tap Watcher"
      manaCost := ManaCost.empty
      types := #[.enchantment]
      triggeredAbilities := #[dmgWatchAb, tapWatchAb] }
  let relicDef : CardDef :=
    { name := "Phase9 Animated Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let gW0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (quiet miniAfterDraw) watcherDef me me)
          watcherDef opp opp)
        bear opp opp)
      relicDef me me
  let oppBear := (gW0.battlefield.filter (·.name == "Event Bear"))[0]!
  let relic := (gW0.battlefield.filter (·.name == "Phase9 Animated Relic"))[0]!
  let gLayered :=
    (gW0.createEffect (.layered (.objects #[oppBear.id]) (.control me) .untilEndOfTurn)).createEffect
      (.additionalCreature relic.id (untilEot := true))
  let cause1 : EventCause := .oneShotEffect (some ⟨201⟩) none (some me)
  let gDmgStolen :=
    gLayered.withBatch (some cause1) fun g =>
      let target := g.object! oppBear.id
      g.dealDamageToPermanent target 1 (source := some (g.snapshot target)) (cause := some cause1)
  let gDmgAnim :=
    gLayered.withBatch (some cause1) fun g =>
      let target := g.object! relic.id
      g.dealDamageToPermanent target 1 (source := some (g.snapshot target)) (cause := some cause1)
  let gTapStolen :=
    gLayered.withBatch (some cause1) fun g =>
      g.becomeTapped (g.object! oppBear.id) (cause := some cause1)
  let gTapAnim :=
    gLayered.withBatch (some cause1) fun g =>
      g.becomeTapped (g.object! relic.id) (cause := some cause1)
  let dmgAndTapSnapOk :=
    (gLayered.object! oppBear.id).controller == some opp &&
    gDmgStolen.waitingTriggers.any (fun wt => wt.controller == me && wt.ability == dmgWatchAb) &&
    !gDmgStolen.waitingTriggers.any (fun wt => wt.controller == opp && wt.ability == dmgWatchAb) &&
    gDmgAnim.waitingTriggers.any (fun wt => wt.controller == me && wt.ability == dmgWatchAb) &&
    gTapStolen.waitingTriggers.any (fun wt => wt.controller == me && wt.ability == tapWatchAb) &&
    gTapAnim.waitingTriggers.any (fun wt => wt.controller == me && wt.ability == tapWatchAb)
  phaseSickOk && dmgAndTapSnapOk

/- Phase 10 isolation:
1. `ManaPool` stores `ManaUnit` provenance (`source` and `restriction`, CR 106.4 /
   106.6) across `manaAdded`, `manaEmptied` (`keptColorless := true` under
   `unspentManaBecomesColorless`), and `manaSpent` (`treasureManaSpentOn` and
   `legendaryManaSpentOn`).
2. `shuffleLibrary` emits `PlayerEvent.shuffled` even on 0-card and 1-card
   libraries (CR 701.24e), and `closeBatch` emits `PlayerEvent.gainedDesignation`
   inside the closing batch.
3. `.commandEmblem` expiration emits `ZoneEvent.ceasedToExist` alongside a pure
   `applyContinuousEffectEvent` table update, and `ringBearerId` is the single
   stored Ring-bearer source of truth.
4. `DelayedTriggerEvent` (`created`, one-shot `consumed`, duration `expired`)
   records explicit `EventCause` provenance on every transition.
5. CR 608.2n / 608.2p / 608.3 mid-resolution stack residency keeps resolving
   spells on `g.stack` across `Pending` pauses, excludes self-targeting on the
   stack (CR 115.5), handles mid-resolution self-exile without moving to the
   graveyard, emits `StackObjectEvent.resolved` on completion, and drains
   `g.continuations` back to `#[]`. -/
namespace Part1G28

private def p10Cause : EventCause := .oneShotEffect (some ⟨1001⟩) none (some me)

-- 2. 0-card and 1-card `PlayerEvent.shuffled` (CR 701.24e) and `gainedDesignation` inside `closeBatch`
private def gEmptyLib0 :=
  quiet ((miniAfterDraw.player me).library.foldl (fun acc id => (acc.move id .exile none (cause := some p10Cause)).1) miniAfterDraw)

private def gShuf0 := gEmptyLib0.shuffleLibrary me

private def _sharedTuple15 := gEmptyLib0.allocObject bear me (.outside me) none
private def gOneAlloc := _sharedTuple15.1
private def oneRaw := _sharedTuple15.2

private def _sharedTuple16 := gOneAlloc.move oneRaw.id (.library me) none (cause := some p10Cause)
private def gOneLib0 := _sharedTuple16.1
private def oneCardId := _sharedTuple16.2

private def gShuf1 := (quiet gOneLib0).shuffleLibrary me

-- 5. CR 608.2n / 608.2p / 608.3 mid-resolution stack residency, CR 115.5, self-exile, and `continuations == #[]`
private def scrySpellDef : CardDef :=
  { name := "Phase10 Scry Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := Effect.scry 2 }}

private def _sharedTuple43 := (quiet miniAfterDraw).allocObject scrySpellDef me .stack (some me)
private def gSp0 := _sharedTuple43.1
private def spObj := _sharedTuple43.2

private def gSpOnStack := gSp0.putStackEntry me spObj.id

private def gSpMid := gSpOnStack.resolveTop

#guard
  -- 1. `ManaUnit` provenance across `manaAdded`, `manaEmptied` (`keptColorless := true`), and `manaSpent`
  let horizonDef : CardDef :=
    { (creature "Phase10 Horizon" ManaCost.empty #[.rogue] 3 3) with
      staticAbilities := #[.unspentManaBecomesColorless] }
  let gTr0 := (addPermanent (quiet miniAfterDraw) horizonDef me me).createTreasureTokens me 1 (cause := some p10Cause)
  let trObj := (gTr0.battlefield.filter (·.printed.isToken))[0]!
  let gTrMana :=
    match gTr0.tapForMana me trObj.id (.colored .green) with
    | .ok g' => g'
    | .error _ => gTr0
  let unitLeg : ManaUnit :=
    { mana := .colored .green
      source := none
      restriction := some .legendarySpell }
  let gManaAdded := gTrMana.record (GameEvent.manaAdded gTrMana.turnNumber me #[unitLeg] (cause := some p10Cause))
  let gManaConv := gManaAdded.emptyManaPools
  let convUnits := (gManaConv.player me).manaPool.units
  let targetSpellId : ObjectId := ⟨7777⟩
  let gManaSpent := gManaConv.record (GameEvent.manaSpent gManaConv.turnNumber me convUnits targetSpellId)
  let manaProvenanceOk :=
    convUnits.size == 2 &&
    convUnits.all (·.mana == .colorless) &&
    convUnits[0]!.source == some trObj.id &&
    convUnits[1]!.restriction == some .legendarySpell &&
    gManaConv.events.any (fun e =>
      match e.change with
      | .rules (.player (.manaEmptied p us true)) =>
        p == me && us.size == 2 && us[0]!.source == some trObj.id &&
          us[1]!.restriction == some .legendarySpell
      | _ => false) &&
    GameEvent.treasureManaSpentOn gManaSpent.events targetSpellId &&
    GameEvent.legendaryManaSpentOn gManaSpent.events targetSpellId
  manaProvenanceOk &&
  allRulesEventsClassified gManaSpent

#guard
  let opp : PlayerId := ⟨1⟩
  let storiedDef : CardDef :=
    { name := "Phase10 Storied Relic"
      manaCost := ManaCost.empty
      types := #[.artifact]
      keywords := #[Keyword.storied] }
  let (gStoryH1, sCard1) := miniAfterDraw.allocObject storiedDef me (.hand me) none
  let (gStoryH2, sCard2) := gStoryH1.allocObject storiedDef me (.hand me) none
  let (gStoryH3, sCard3) := gStoryH2.allocObject storiedDef me (.hand me) none
  let gStoryDone :=
    (quiet gStoryH3).withBatch (some p10Cause) fun g =>
      let (g, _) := g.putOntoBattlefield sCard1.id me (cause := some p10Cause)
      let (g, _) := g.putOntoBattlefield sCard2.id me (cause := some p10Cause)
      (g.putOntoBattlefield sCard3.id me (cause := some p10Cause)).1
  let shufAndDesigOk :=
    gShuf0.pending == .none &&
    gShuf0.events.any (fun e =>
      match e.change with
      | .rules (.player (.shuffled p ord)) => p == me && ord.isEmpty
      | _ => false) &&
    gShuf1.pending == .none &&
    gShuf1.events.any (fun e =>
      match e.change with
      | .rules (.player (.shuffled p ord)) => p == me && ord == #[oneCardId]
      | _ => false) &&
    (gStoryDone.player me).enduringStory &&
    gStoryDone.events.any (fun e =>
      match e.change with
      | .rules (.player (.gainedDesignation p .enduringStory)) => p == me && e.batch.any (·.raw > 0)
      | _ => false)
  -- 3. `.commandEmblem` expiration (`ZoneEvent.ceasedToExist` + pure `applyContinuousEffectEvent`) & `ringBearerId`
  let (gEmb0, embObj) := (quiet miniAfterDraw).allocObject
    { name := "Phase10 Emblem", types := #[] } me .command (some me)
  let embEffId : EffectId := ⟨1050⟩
  let gEmbCreated :=
    gEmb0.record (GameEvent.effectCreated gEmb0.turnNumber embEffId
      (.commandEmblemUntilTurnOf embObj.id opp) p10Cause)
  let gEmbPureApplier :=
    gEmbCreated.applyChange (.rules (.continuousEffect (.expired embEffId)))
  let gEmbExpired := gEmbCreated.expireEffectById embEffId (cause := some (.turnBased .expireAtStepBegin))
  let gRing0 := addPermanent (quiet miniAfterDraw) bear me me
  let ringBear := (gRing0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gRing1 := gRing0.record (GameEvent.ringTempted gRing0.turnNumber me (some ringBear.id) 1 (cause := some p10Cause))
  let emblemAndRingOk :=
    !gEmbPureApplier.activeEffects.any (·.1 == embEffId) &&
    (gEmbPureApplier.findObject? embObj.id).isSome &&
    !gEmbExpired.activeEffects.any (·.1 == embEffId) &&
    (gEmbExpired.findObject? embObj.id).isNone &&
    gEmbExpired.events.any (fun e =>
      match e.change with
      | .rules (.zone (.ceasedToExist eo)) => eo.id == some embObj.id
      | _ => false) &&
    (gRing1.player me).ringBearerId == some ringBear.id &&
    gRing1.isRingBearer me (gRing1.object! ringBear.id)
  shufAndDesigOk &&
  allRulesEventsClassified gStoryDone &&
  emblemAndRingOk &&
  allRulesEventsClassified gEmbExpired &&
  allRulesEventsClassified gRing1

#guard
  -- 4. `DelayedTriggerEvent` (`created`, one-shot `consumed`, duration `expired`) + cause totality
  let gDt0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me) hero me me
  let dtBear := (gDt0.battlefield.filter (·.name == "Event Bear"))[0]!
  let dtHero := (gDt0.battlefield.filter (·.name == "Event Hero"))[0]!
  let dtOneShot : DelayedTrigger :=
    { controller := me, source := some dtHero, kind := .endStepSacrifice dtBear.id, cause := p10Cause }
  let dtUntilEot : DelayedTrigger :=
    { controller := me, source := some dtHero, kind := .onAttackThisTurn Effect.triggerPumpTargetPerPlains, cause := p10Cause }
  let gDtReg := ((gDt0.registerDelayedTrigger dtOneShot).registerDelayedTrigger dtUntilEot).record
    (GameEvent.stepBegan gDt0.turnNumber .postcombatMain gDt0.activePlayer)
  let gDtConsumed := gDtReg.beginStep .end
  let gDtExpired := gDtConsumed.clearTurnActivations
  let delayedTriggerEventsOk :=
    gDtReg.events.any (fun e =>
      match e.change with
      | .rules (.delayedTrigger (.created dt)) => dt == dtOneShot
      | _ => false) &&
    gDtConsumed.events.any (fun e =>
      match e.change with
      | .rules (.delayedTrigger (.consumed dt)) => dt == dtOneShot
      | _ => false) &&
    !gDtConsumed.delayedTriggers.any (·.kind == .endStepSacrifice dtBear.id) &&
    gDtConsumed.delayedTriggers.any (·.kind == .onAttackThisTurn Effect.triggerPumpTargetPerPlains) &&
    gDtExpired.events.any (fun e =>
      match e.change with
      | .rules (.delayedTrigger (.expired dt)) => dt == dtUntilEot
      | _ => false) &&
    gDtExpired.delayedTriggers.isEmpty &&
    allRulesEventsClassified gDtExpired
  let midStackOk :=
    (match gSpMid.pending with | .scry p 2 _ => p == me | _ => false) &&
    gSpMid.stack.any (·.objectId == spObj.id) &&
    (gSpMid.findObject? spObj.id).any (·.zone == .stack) &&
    gSpMid.resolvingSpell == some spObj.id &&
    !gSpMid.continuations.isEmpty &&
    !(gSpMid.legalStackSpellTargets (fun _ => true) (some spObj.id)).contains (.card spObj.id) &&
    !gSpMid.events.any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved ..)) => true
      | _ => false)
  delayedTriggerEventsOk &&
  midStackOk

#guard
  let keepScry2 (g : Game) : Game :=
    match g.apply me (.scry (g.scryLookedIds me 2) #[]) with
    | .ok g' => g'
    | .error _ => g
  let gSpDone := keepScry2 gSpMid
  let doneStackOk :=
    gSpDone.pending == .none &&
    gSpDone.stack.isEmpty &&
    gSpDone.continuations.isEmpty &&
    gSpDone.resolvingSpell.isNone &&
    gSpDone.objects.any (fun o => o.name == "Phase10 Scry Instant" && o.zone == .graveyard me) &&
    gSpDone.events.any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved eo ..)) => eo.id == some spObj.id
      | _ => false) &&
    allRulesEventsClassified gSpDone
  let (gSpMidExiled, exiledSpId) := gSpMid.move spObj.id .exile none (cause := some p10Cause)
  let gSpSelfExileDone := keepScry2 gSpMidExiled
  let selfExileOk :=
    gSpSelfExileDone.stack.isEmpty &&
    gSpSelfExileDone.continuations.isEmpty &&
    (gSpSelfExileDone.findObject? exiledSpId).any (·.zone == .exile) &&
    !gSpSelfExileDone.objects.any (fun o => o.name == "Phase10 Scry Instant" && o.zone == .graveyard me) &&
    gSpSelfExileDone.events.any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved eo ..)) => eo.id == some spObj.id
      | _ => false) &&
    allRulesEventsClassified gSpSelfExileDone
  doneStackOk &&
  selfExileOk &&
  noOneShotCauses gShuf0 &&
  gShuf0.nextEffectId == gEmptyLib0.nextEffectId &&
  noOneShotCauses gShuf1 &&
  gShuf1.nextEffectId == gOneLib0.nextEffectId

end Part1G28


/- Phase 10 review-invariant suite:
1. Painland `activateManaAbility` records `.gameRule .abilityActivated` on life loss without bumping `nextEffectId` (even inside `withResolvingContext`).
2. `applyPermanentAction` (`.untap`, `.doubleStrikeCounter`, `.tapAndStun`) and `replaceUntap` / `wrapReplacedCause` outside `withResolvingContext` record non-one-shot causes and leave `nextEffectId` unchanged.
3. `temptWithTheRing`, `finishScry`, `finishSurveil`, and `supplyOrder` leave `nextEffectId` unchanged outside `withResolvingContext` and share one minted `EffectId` inside `withResolvingContext`.
4. `shuffleLibrary` on a 2+-card library transitions to `Pending.resolveRandom (.shuffleLibrary p)` even if `g.pending != .none`, and `shuffleThen` chains `PendingReplacement.shuffleThen` behind an as-enters choice instead of recording an unrandomized order.
5. `beholdAndMaybeUntap` mints two distinct `EffectId`s across its two instructions ("Behold X. If you do, untap") when resolving and allocates zero `EffectId`s outside resolution.
6. `becomePrepared`, `unprepare` (`.gameRule .spellCast`), and `phaseOut` (`.turnBased .phaseInOut`) allocate zero one-shot `EffectId`s outside `withResolvingContext` and share one `EffectId` inside `withResolvingContext`.
7. `Start.start` and `allocObject` / `insertObject` materialize objects via `EngineChange.materializeObject` without emitting `ZoneEvent.created`, driving tier-3 `materializedAt` timestamps and `hasSummoningSickness`. -/
namespace Part1G29

-- 2. Direct permanent helpers and stun-counter `replaceUntap` outside resolution
private def gAct0 :=
  let g := addPermanent miniAfterDraw bear me me
  let bid := (g.battlefield.filter (·.name == "Event Bear"))[0]!.id
  quiet (setTapped (g.recordPutCounters bid .stun 1) bid true)

private def actBear := (gAct0.battlefield.filter (·.name == "Event Bear"))[0]!

private def roomDef : CardDef :=
  { name := "Phase10 Room"
    types := #[.land]
    staticAbilities := #[.entersTappedChooseColor] }

private def dragonCreatureDef : CardDef :=
  creature "Phase10 Dragon" ManaCost.empty #[.dragon] 4 4

#guard
  -- 1. Painland mana ability life-loss cause
  let painLandDef : CardDef :=
    { name := "Phase10 Painland"
      types := #[.land]
      activatedAbilities := #[ActivatedAbility.manaAbility
        (.oneOf (.explicit #[.colored .red, .colored .white]) (.const 1)) (damageYou := 1)] }
  let gPain0 := quiet (addPermanent miniAfterDraw painLandDef me me)
  let painObj := (gPain0.battlefield.filter (·.name == "Phase10 Painland"))[0]!
  let gPainQuiet :=
    match gPain0.activateManaAbility me painObj.id 0 #[.colored .red] with
    | .ok g' => g'
    | .error _ => gPain0
  let gPainRes :=
    gPain0.withResolvingContext (some painObj.id) me (fun g =>
      match g.activateManaAbility me painObj.id 0 #[.colored .red] with
      | .ok g' => g'
      | .error _ => g)
  let painCauses (g : Game) :=
    g.events.filterMap (fun e =>
      match e.change with
      | .rules (.life (.lost ..)) => e.cause?
      | _ => none)
  let painOk :=
    gPainQuiet.nextEffectId == gPain0.nextEffectId &&
    painCauses gPainQuiet == #[.gameRule .abilityActivated] &&
    gPainRes.nextEffectId == gPain0.nextEffectId &&
    painCauses gPainRes == #[.gameRule .abilityActivated] &&
    noOneShotCauses gPainQuiet &&
    noOneShotCauses gPainRes
  let gUntapStun := gAct0.untapPermanent actBear
  let gDbl := gAct0.recordPutCounters actBear.id .doubleStrike 1
  let gTapStun := (gAct0.becomeTapped actBear).recordPutCounters actBear.id .stun 1
  let stunCauses :=
    gUntapStun.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let permActionOk :=
    gUntapStun.nextEffectId == gAct0.nextEffectId &&
    stunCauses == #[.replaced { kind := .stunCounterUntap, object := some actBear.id } (.turnBased .untapAll)] &&
    gDbl.nextEffectId == gAct0.nextEffectId &&
    gTapStun.nextEffectId == gAct0.nextEffectId &&
    noOneShotCauses gUntapStun &&
    noOneShotCauses gDbl &&
    noOneShotCauses gTapStun
  painOk &&
  permActionOk

#guard
  -- 3. `temptWithTheRing`, `finishScry`, `finishSurveil`, `supplyOrder` outside vs inside resolution
  let gRingQuiet := gAct0.temptWithTheRing me
  let gRingRes := gAct0.withResolvingContext (some actBear.id) me (fun g => g.temptWithTheRing me)
  let ringResIds := (GameEvent.oneShotEffectsWithId gRingRes.events).map Prod.fst
  let gScry0 := (gAct0.beginScry me 1)
  let gScryQuiet :=
    match gScry0.finishScry me (gScry0.scryLookedIds me 1) #[] with
    | .ok g' => g'
    | .error _ => gScry0
  let gSurv0 := (gAct0.beginSurveil me 1)
  let gSurvQuiet :=
    match gSurv0.finishSurveil me #[] (gSurv0.scryLookedIds me 1) with
    | .ok g' => g'
    | .error _ => gSurv0
  let resolvingHelpersOk :=
    gRingQuiet.nextEffectId == gAct0.nextEffectId &&
    gRingRes.nextEffectId == gAct0.nextEffectId + 1 &&
    ringResIds.size == 2 &&
    ringResIds[0]! == ringResIds[1]! &&
    gScryQuiet.nextEffectId == gAct0.nextEffectId &&
    gSurvQuiet.nextEffectId == gAct0.nextEffectId &&
    noOneShotCauses gRingQuiet &&
    noOneShotCauses gScryQuiet &&
    noOneShotCauses gSurvQuiet
  -- 4. `shuffleLibrary` with `pending != .none` and `shuffleThen` behind an as-enters choice
  let gPending2 := gAct0.change (.pending (.scry me 1 1))
  let gShufWhilePending := gPending2.shuffleLibrary me
  let gSearchAsEnters0 := quiet (insertObject miniAfterDraw roomDef me (.library me))
  let roomLibId := ((gSearchAsEnters0.player me).library.filter (fun id => (gSearchAsEnters0.object! id).name == "Phase10 Room"))[0]!
  let gSearchAsEntersMid :=
    gSearchAsEnters0.withResolvingContext none me (fun g =>
      g.finishLibrarySearch me #[roomLibId] (.battlefield true) none "land card")
  let midNoPrematureShuffled :=
    (match gSearchAsEntersMid.pending with
     | .chooseReplacement p cs =>
       p == me && cs.any (fun c => match c.kind with | .asEntersChooseColor _ => true | _ => false)
     | _ => false) &&
    !gSearchAsEntersMid.events.any (fun e =>
      match e.change with | .rules (.player (.shuffled ..)) => true | _ => false)
  let gSearchAfterColor :=
    match gSearchAsEntersMid.apply me (.chooseMode 1) with
    | .ok g' => g'
    | .error _ => gSearchAsEntersMid
  let shuffleGuardOk :=
    (gAct0.player me).library.size > 1 &&
    gShufWhilePending.pending == .resolveRandom (.shuffleLibrary me) &&
    !gShufWhilePending.events.any (fun e =>
      match e.change with | .rules (.player (.shuffled ..)) => true | _ => false) &&
    midNoPrematureShuffled &&
    gSearchAfterColor.pending == .resolveRandom (.shuffleLibrary me)
  resolvingHelpersOk &&
  shuffleGuardOk

#guard
  -- 5. `beholdQuality` + `untapPermanent` mints two distinct `EffectId`s when resolving and zero outside resolution
  let dragonLandDef : CardDef :=
    { name := "Phase10 Dragon Roost"
      types := #[.land] }
  let gBeh0 :=
    let g := addPermanent (addPermanent miniAfterDraw dragonLandDef me me) dragonCreatureDef me me
    let lid := (g.battlefield.filter (·.name == "Phase10 Dragon Roost"))[0]!.id
    quiet (setTapped g lid true)
  let dLand := (gBeh0.battlefield.filter (·.name == "Phase10 Dragon Roost"))[0]!
  let gBehQuiet := (gBeh0.beholdQuality me .dragon).untapPermanent dLand
  let gBehRes := gBeh0.withResolvingContext (some dLand.id) me (fun g =>
    (g.beholdQuality me .dragon).untapPermanent (g.object! dLand.id))
  let behResIds := (GameEvent.oneShotEffectsWithId gBehRes.events).map Prod.fst
  let beholdUntapOk :=
    gBehQuiet.nextEffectId == gBeh0.nextEffectId &&
    !(gBehQuiet.object! dLand.id).status.tapped &&
    gBehRes.nextEffectId == gBeh0.nextEffectId + 2 &&
    behResIds.size == 2 &&
    behResIds[0]! != behResIds[1]! &&
    noOneShotCauses gBehQuiet &&
    allRulesEventsClassified gBehRes
  beholdUntapOk

#guard
  -- 6. `becomePrepared`, `unprepare`, and `phaseOut` outside vs inside resolution
  let prepDef : CardDef :=
    { creature "Phase10 Prepared" ManaCost.empty #[.knight] 2 2 with
      subFaces := #[{ kind := .prepare, name := "Phase10 Seed" }] }
  let gPrep0 := quiet (addPermanent miniAfterDraw prepDef me me)
  let prepObj := (gPrep0.battlefield.filter (·.name == "Phase10 Prepared"))[0]!
  let gPrepQuiet := gPrep0.becomePrepared prepObj
  let prepQuietOneShots := GameEvent.oneShotEffectsWithId gPrepQuiet.events
  let gUnprepQuiet := (quiet gPrepQuiet).unprepare (gPrepQuiet.object! prepObj.id)
  let unprepCauses :=
    gUnprepQuiet.events.filterMap (fun e =>
      match e.change with
      | .rules (.permanent (.designation _ .prepared false)) => e.cause?
      | _ => none)
  let gPrepRes := gPrep0.withResolvingContext (some prepObj.id) me (fun g => g.becomePrepared prepObj)
  let prepResIds := (GameEvent.oneShotEffectsWithId gPrepRes.events).map Prod.fst
  let prepEffOneShots :=
    gPrepRes.events.filterMap (fun e =>
      match e.change with
      | .rules (.continuousEffect (.created ..)) => e.cause?.bind EventCause.oneShotEffectId?
      | _ => none)
  let gPhaseQuiet := gPrep0.phaseOut prepObj
  let gPhaseRes := gPrep0.withResolvingContext (some prepObj.id) me (fun g => g.phaseOut prepObj)
  let phaseResIds := (GameEvent.oneShotEffectsWithId gPhaseRes.events).map Prod.fst
  let prepAndPhaseOk :=
    prepQuietOneShots.isEmpty &&
    gUnprepQuiet.nextEffectId == gPrepQuiet.nextEffectId &&
    unprepCauses == #[.gameRule .spellCast] &&
    prepResIds.size == 2 &&
    prepResIds[0]! == prepResIds[1]! &&
    prepEffOneShots == #[prepResIds[0]!] &&
    gPhaseQuiet.nextEffectId == gPrep0.nextEffectId &&
    gPhaseRes.nextEffectId == gPrep0.nextEffectId + 1 &&
    phaseResIds.size == 1 &&
    noOneShotCauses gPrepQuiet &&
    noOneShotCauses gUnprepQuiet &&
    noOneShotCauses gPhaseQuiet &&
    allRulesEventsClassified gPhaseRes
  prepAndPhaseOk

#guard
  -- 7. `allocObject` / `insertObject` materialize via `EngineChange.materializeObject` (0 `ZoneEvent.created`, tier-1 timestamps)
  let auraDef : CardDef := enchantment "Phase10 Aura" ManaCost.empty "Enchant creature"
  let gTs0 := insertObject (quiet started) bear me .battlefield (some me)
    { summoningSick := true, counters := #[(.plusOnePlusOne, 1)] }
  let tsBear := (gTs0.battlefield.filter (·.name == "Event Bear"))[0]!
  let (gTs1, tsAura) := gTs0.allocObject auraDef me .battlefield (some me) (attachedTo := some tsBear.id)
  let hasZoneCreated (evs : Array GameEvent) : Bool :=
    evs.any (fun e => match e.change with | .rules (.zone (.created ..)) => true | _ => false)
  let createdTsOk :=
    !hasZoneCreated started.events &&
    !hasZoneCreated gTs1.events &&
    (gTs1.objectEntryTimestamp tsBear).1 == 1 &&
    (gTs1.counterTimestamp tsBear.id .plusOnePlusOne).1 == 1 &&
    (gTs1.attachmentTimestamp tsAura tsBear.id).1 == 1 &&
    gTs1.hasSummoningSickness tsBear &&
    noOneShotCauses started &&
    noOneShotCauses gTs1
  createdTsOk

#guard
  -- 8. Round-2 continuation-frame & 0-card `shuffleThen` invariants:
  --    (a) `requestShuffle` with `after != .none` on a quiet board keeps `afterRandom` without minting `EffectId`
  --    (b) 0-card remaining library `shuffleThen` behind an as-enters choice waits for the choice before shuffling or running `onDone`
  --    (c) `applyGainLifeSearchBasicPlusOne` on a quiet board keeps `plusOneAfterSearch` and adds the +1/+1 counter without minting `EffectId`
  let gEmptyForReq :=
    quiet ((miniAfterDraw.player me).library.foldl (fun acc id => (acc.move id .exile none (cause := some testCause)).1) miniAfterDraw)
  let gReq0 := gEmptyForReq.requestShuffle me (.gainLife me 1)
  let gReqMany := gAct0.requestShuffle me (.gainLife me 1)
  let gReqManyDone :=
    match gReqMany.supplyOrder (gReqMany.player me).library with
    | .ok g' => g'
    | .error _ => gReqMany
  let gZeroAfterSearch0 :=
    let g := addPermanent gEmptyForReq dragonCreatureDef me me
    quiet (insertObject g roomDef me (.library me))
  let onlyRoomId := (gZeroAfterSearch0.player me).library[0]!
  let gZeroMid :=
    gZeroAfterSearch0.finishLibrarySearch me #[onlyRoomId] (.battlefield true)
      (some (.life (.gain .you (.const 1)))) "land card"
  let zeroMidDeferred :=
    (match gZeroMid.pending with
     | .chooseReplacement p cs =>
       p == me && cs.any (fun c => match c.kind with | .asEntersChooseColor _ => true | _ => false)
     | _ => false) &&
    !gZeroMid.events.any (fun e =>
      match e.change with
      | .rules (.player (.shuffled ..)) => true
      | .rules (.life (.gained ..)) => true
      | _ => false)
  let gZeroDone :=
    match gZeroMid.apply me (.chooseMode 1) with
    | .ok g' => g'
    | .error _ => gZeroMid
  let basicPlainsDef : CardDef :=
    { name := "Plains", types := #[.land], supertypes := #[.basic], subtypes := #[.plains] }
  let gRestTech0 :=
    let g := addPermanent gEmptyForReq bear me me
    quiet (insertObject g basicPlainsDef me (.library me))
  let restBear := (gRestTech0.battlefield.filter (·.name == "Event Bear"))[0]!
  let basicLibId := (gRestTech0.player me).library[0]!
  let gRestMid :=
    gRestTech0.applyEffect me (Effect.gainLifeSearchBasicPlusOne 2) #[.permanent restBear.id, .player me]
  let gRestDone :=
    match gRestMid.answerResolutionChoice me (.objects #[basicLibId]) with
    | .ok g' => g'
    | .error _ => gRestMid
  let round2ContinuationOk :=
    gReq0.afterRandom == .gainLife me 1 &&
    gReq0.nextEffectId == gEmptyForReq.nextEffectId &&
    noOneShotCauses gReq0 &&
    gReqMany.afterRandom == .gainLife me 1 &&
    gReqManyDone.nextEffectId == gAct0.nextEffectId &&
    noOneShotCauses gReqManyDone &&
    zeroMidDeferred &&
    gZeroDone.events.any (fun e => match e.change with | .rules (.player (.shuffled ..)) => true | _ => false) &&
    gZeroDone.events.any (fun e => match e.change with | .rules (.life (.gained _ 1)) => true | _ => false) &&
    gZeroDone.nextEffectId == gZeroMid.nextEffectId &&
    noOneShotCauses gZeroDone &&
    (gRestDone.object! restBear.id).status.plusOnePlusOne == 1 &&
    gRestDone.nextEffectId == gRestTech0.nextEffectId &&
    noOneShotCauses gRestDone
  round2ContinuationOk

-- Phase 11: Non-token materialization vs `ZoneEvent.created`, `Game.snapshot`
-- Layer 1–7 snapshots, CR 614.12 / 702.34a replacements, `*/*` CDA creature
-- spells on the stack, and CR 702.73a off-battlefield changeling search/behold.

end Part1G29

namespace Part1G30

private def actBearDef : CardDef := {
  bear with
  activatedAbilities := #[{ cost := CostSpec.empty, effect := {} }]
}

private def gAb0 := quiet (addPermanent miniAfterDraw actBearDef me me)

private def baseBear := (gAb0.battlefield.filter (·.name == "Event Bear"))[0]!

#guard
  let hasCreated (evs : Array GameEvent) : Bool :=
    evs.any fun e => match e.change with | .rules (.zone (.created ..)) => true | _ => false
  let hasMaterialized (evs : Array GameEvent) : Bool :=
    evs.any fun e => match e.change with | .engine (.materializeObject ..) => true | _ => false
  -- 1. Materialization vs `ZoneEvent.created` isolation
  let gSb0 := quiet (miniAfterDraw.change (.player me (.sideboard #[bear])))
  let gSb1 := gSb0.materializeSideboard me
  let gEmb := (quiet miniAfterDraw).createCommandObject me { name := "Phase11 Emblem", types := #[] }
  let gAbStack := gAb0.putTriggeredAbilityOnStack me baseBear (.onEnterDraw 1) "enters"
  let gActStack :=
    match gAb0.activateAbility me baseBear.id 0 with
    | .ok g => g
    | .error _ => gAb0
  let (gTok, _) := gAb0.createToken me treasureToken
  let gPrepCopy := gAb0.createPreparedCopy baseBear { kind := .prepare, name := "Phase11 Seed" }
  let hasTrigPut (evs : Array GameEvent) : Bool :=
    evs.any fun e => match e.change with | .rules (.triggerQueue (.putOnStack ..)) => true | _ => false
  let materializeIsolationOk :=
    !hasCreated started.events && hasMaterialized started.events &&
    !hasCreated gSb1.events && hasMaterialized gSb1.events &&
    !hasCreated gEmb.events && hasMaterialized gEmb.events &&
    !hasCreated gAbStack.events && hasTrigPut gAbStack.events &&
    !hasCreated gActStack.events && hasMaterialized gActStack.events &&
    hasCreated gTok.events &&
    hasCreated gPrepCopy.events
  -- 2. `Game.snapshot` planeswalker loyalty, `attached` `previous`, and per-ability `resolved`
  let rockDef : CardDef := { name := "Phase11 Rock", types := #[.artifact] }
  let loyaltyWatcherDef : CardDef := {
    name := "Phase11 Loyalty Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern .youPutLoyaltyCounters (Instruction.drawFixed 1)]
  }
  let gPw0 := addPermanent (addPermanent miniAfterDraw rockDef me me) loyaltyWatcherDef me me
  let pwRock := (gPw0.battlefield.filter (·.name == "Phase11 Rock"))[0]!
  let gPw1 := quiet (gPw0.createEffect
    (.layered (.objects #[pwRock.id]) (.types .add #[.planeswalker] #[.jace] #[]) .untilEndOfTurn))
  let gPw2 := gPw1.withBatch none fun g =>
    g.recordPutCounters pwRock.id .loyalty 1 (byPlayer := some me)
  let pwSnapOk :=
    gPw2.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object eo) .loyalty (.put 1) (some p))) =>
        eo.id == some pwRock.id && p == me && eo.types.contains .planeswalker
      | _ => false) &&
    gPw2.waitingTriggers.any (·.pattern == .youPutLoyaltyCounters)
  materializeIsolationOk &&
  pwSnapOk

#guard
  let eqDef : CardDef := { name := "Phase11 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let bear2Def : CardDef := creature "Event Bear 2" ManaCost.empty #[.bear] 2 2
  let gEq0 := quiet (addPermanent (addPermanent gAb0 bear2Def me me) eqDef me me)
  let eqObj := (gEq0.battlefield.filter (·.name == "Phase11 Blade"))[0]!
  let host1 := (gEq0.battlefield.filter (·.name == "Event Bear"))[0]!
  let host2 := (gEq0.battlefield.filter (·.name == "Event Bear 2"))[0]!
  let gEq1 := gEq0.attachSourceTo eqObj host1
  let gEq2 := gEq1.attachSourceTo (gEq1.object! eqObj.id) host2
  let eqAttached := gEq2.events.filterMap fun e =>
    match e.change with
    | .rules (.permanent (.attached eo hid prev)) => some (eo, hid, prev)
    | _ => none
  let attachedPrevOk :=
    eqAttached.size == 2 &&
    eqAttached[0]!.1.subtypes.contains .equipment &&
    eqAttached[0]!.2.1 == host1.id &&
    eqAttached[0]!.2.2 == none &&
    eqAttached[1]!.1.subtypes.contains .equipment &&
    eqAttached[1]!.2.1 == host2.id &&
    eqAttached[1]!.2.2 == some host1.id
  let abA : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.triggerBelladonnaTokenReward
  let abB : TriggeredAbility := TriggeredAbility.mkTrigger .stepYourUpkeep Effect.triggerBelladonnaTokenReward
  let gRes0 := quiet gAb0
  let gRes1 := (gRes0.putTriggeredAbilityOnStack me baseBear abA "enters").resolveTop
  let gRes2 := (gRes1.putTriggeredAbilityOnStack me (gRes1.object! baseBear.id) abB "upkeep").resolveTop
  let gRes3 := (gRes2.putTriggeredAbilityOnStack me (gRes2.object! baseBear.id) abA "enters").resolveTop
  let resolvedEvents := gRes3.events.filterMap fun e =>
    match e.change with
    | .rules (.stackObject (.resolved obj ord sid ab?)) => some (ord, obj, sid, ab?)
    | _ => none
  let perAbilityResolvedOk :=
    resolvedEvents.size == 3 &&
    resolvedEvents[0]!.1 == 1 && resolvedEvents[0]!.2.2.1 == some baseBear.id && resolvedEvents[0]!.2.2.2 == some abA &&
    resolvedEvents[1]!.1 == 1 && resolvedEvents[1]!.2.2.1 == some baseBear.id && resolvedEvents[1]!.2.2.2 == some abB &&
    resolvedEvents[2]!.1 == 2 && resolvedEvents[2]!.2.2.1 == some baseBear.id && resolvedEvents[2]!.2.2.2 == some abA
  attachedPrevOk &&
  perAbilityResolvedOk

#guard
  -- 3. CR 614.12 clone & Layer 6 ability-loss ETB lookahead + CR 702.34a `.flashbackUntilEot`
  let tappedPwDef : CardDef := {
    name := "Phase11 Tapped Walker"
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 4
    staticAbilities := #[.entersTapped]
  }
  let (gClone0, cloneCand) := miniAfterDraw.allocObject bear me (.outside me) (some me)
  let gClone1 := gClone0.createEffect (.layered (.objects #[cloneCand.id]) (.copy tappedPwDef) .indefinite)
  let cloneEtb := gClone1.applyEtbReplacements (gClone1.object! cloneCand.id)
  let humCreatureDef : CardDef := {
    name := "Phase11 Counters Bear"
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    staticAbilities := #[.entersTapped, .entersWithPlusOneCounters 2]
  }
  let (gHum0, humCand) := miniAfterDraw.allocObject humCreatureDef me (.outside me) (some me)
  let gHum1 := gHum0.createEffect (.layered (.creaturesControlledBy me) (.abilities {} .all) .indefinite)
  let humEtb := gHum1.applyEtbReplacements (gHum1.object! humCand.id)
  let boltDef : CardDef := { name := "Phase11 Bolt", types := #[.instant] }
  let (gFb0, fbSpell) := (quiet miniAfterDraw).allocObject boltDef me .stack (some me)
  let gFb1 := quiet (gFb0.createEffect (.flashbackUntilEot fbSpell.id))
  let (gFbMoved, fbNewId) := gFb1.move fbSpell.id (.graveyard me) none
  let fbExiledOk :=
    (gFbMoved.object! fbNewId).zone == .exile &&
    gFbMoved.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved _ _ .stack .exile ..)), some (.replaced rep _) =>
        rep.kind == .flashbackExile && rep.object == some fbSpell.id
      | _, _ => false)
  let etbAndFlashbackOk :=
    cloneEtb.candidate.status.tapped &&
    cloneEtb.entersWith.count .loyalty == 4 &&
    !humEtb.candidate.status.tapped &&
    humEtb.entersWith.count .plusOnePlusOne == 0 &&
    fbExiledOk
  -- 4. `*/*` CDA creature spells on the stack
  let cdaSpellDef : CardDef := {
    name := "Phase11 Lands Avatar"
    types := #[.creature]
    subtypes := #[.avatar]
    staticAbilities := #[.powerToughnessEqualLandsYouControl]
  }
  let forestDef : CardDef := { name := "Forest", types := #[.land], subtypes := #[.forest] }
  let gCda0 := addPermanent (addPermanent (addPermanent miniAfterDraw forestDef me me) forestDef me me) forestDef me me
  let (gCda1, cdaSpell) := gCda0.allocObject cdaSpellDef me .stack (some me)
  let gCda2 := gCda1.change (.pushStack { objectId := cdaSpell.id, controller := me, targets := #[] })
  let stackCdaOk :=
    gCda2.snapshotPower cdaSpell == 3 &&
    gCda2.snapshotToughness cdaSpell == 3 &&
    (gCda2.snapshot cdaSpell).power == some 3 &&
    (gCda2.snapshot cdaSpell).toughness == some 3 &&
    (gCda2.legalTargetsForSpec opp (.creatureSpellPTAtMost 3) none).contains (.card cdaSpell.id) &&
    !(gCda2.legalTargetsForSpec opp (.creatureSpellPTAtMost 2) none).contains (.card cdaSpell.id)
  -- 5. CR 702.73a off-battlefield changeling behold & subtype queries
  let changelingDef : CardDef := {
    name := "Phase11 Changeling"
    types := #[.creature]
    subtypes := #[.shapeshifter]
    keywords := #[Keyword.changeling]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let gCh0 := quiet (insertObject (emptyHand miniAfterDraw me) changelingDef me (.hand me))
  let gChDragon := gCh0.beholdQuality me .dragon (cause := some (.gameRule .spellCast))
  let gChForest := gCh0.beholdQuality me .forest (cause := some (.gameRule .spellCast))
  let changelingOffBfOk :=
    changelingDef.hasSubtype .dragon &&
    !changelingDef.hasSubtype .forest &&
    !changelingDef.hasSubtype .equipment &&
    gChDragon.events.any (fun e => match e.change with | .rules (.player (.beheld p sub)) => p == me && sub == .dragon | _ => false) &&
    !gChForest.events.any (fun e => match e.change with | .rules (.player (.beheld ..)) => true | _ => false)
  etbAndFlashbackOk &&
  stackCdaOk &&
  changelingOffBfOk

#guard
  -- 6. Off-battlefield token-creation probe (Draconic Visitor ruling 782), CR 707.2
  --    `isToken` + arrival status preservation across `entersAsCopy` / `entersBackFaceUp`,
  --    and tier-1 timestamps for `TriggerQueueEvent.putOnStack` / `CastEvent.abilityActivated`.
  let bilboDef : CardDef := {
    name := "Phase11 Bilbo"
    types := #[.enchantment]
    staticAbilities := #[.foodAlsoCreatesTreasure]
  }
  let visitorDef : CardDef := {
    name := "Phase11 Visitor"
    types := #[.enchantment]
    staticAbilities := #[.artifactTokensBecomeDragons]
  }
  let foodTemplate : CardDef := {
    name := "Food"
    types := #[.artifact]
    subtypes := #[.food]
  }
  let gProbe0 := quiet (addPermanent (addPermanent miniAfterDraw bilboDef me me) visitorDef me me)
  let gProbeBfLeaks :=
    quiet ((gProbe0.createEffect
      (.layered (.creaturesControlledBy me) (.types .add #[.artifact] #[.food] #[]) .indefinite)).createEffect
      (.layered (.creaturesControlledBy me) (.copy foodTemplate) .indefinite))
  let (probeBatchesPlain, probeAppPlain, probeChoicePlain) := gProbeBfLeaks.replaceTokenCreationChoice {
    controller := me
    printed := humanSoldierToken
    count := 1
  }
  let gProbeWildcard :=
    quiet (gProbeBfLeaks.createEffect
      (.replacement {
        id := { kind := .entersAsCopy }
        affectedPlayer := me
        kind := .entersAsCopy none foodTemplate
      } .untilEndOfTurn))
  let (_, _, probeChoiceCopy) := gProbeWildcard.replaceTokenCreationChoice {
    controller := me
    printed := humanSoldierToken
    count := 1
  }
  let tokenProbeOk :=
    probeBatchesPlain.size == 1 &&
    probeBatchesPlain[0]!.printed.name == "Human Soldier" &&
    probeAppPlain.isEmpty &&
    probeChoicePlain.isNone &&
    probeChoiceCopy.any (fun (p, cs) => p == me && cs.size == 2)
  tokenProbeOk

#guard
  let dfcNontokenTemplate : CardDef := {
    name := "Phase11 Siege Front"
    types := #[.enchantment]
    staticAbilities := #[
      .asEntersChooseNamedAnchors #["Mardu", "Jeskai"],
      .asEntersChooseCardType,
      .entersPrepared
    ]
    isToken := false
    otherFace := some {
      name := "Phase11 Siege Back"
      types := #[.creature]
      power := some (.fixed 4)
      toughness := some (.fixed 4)
      staticAbilities := #[
        .asEntersChooseNamedAnchors #["Mardu", "Jeskai"],
        .entersPrepared
      ]
      isToken := false
    }
  }
  let gTokCopy0 := quiet (miniAfterDraw.createEffect
    (.replacement {
      id := { kind := .entersAsCopy }
      affectedPlayer := me
      kind := .entersAsCopy none dfcNontokenTemplate
    } .untilEndOfTurn))
  let (gTokCopy1a, _) := gTokCopy0.createOneToken me humanSoldierToken
  let gTokCopy1 := applyIdle (applyIdle gTokCopy1a)
  let placedTokCopied := (gTokCopy1.battlefield.filter (·.name == "Phase11 Siege Front"))[0]!
  let gTokBack0 := quiet (gTokCopy0.createEffect
    (.replacement {
      id := { kind := .entersBackFaceUp }
      affectedPlayer := me
      kind := .entersBackFaceUp none
    } .untilEndOfTurn))
  let (gTokBack1a, _) := gTokBack0.createOneToken me humanSoldierToken
  let gTokBack1 := applyIdle gTokBack1a
  let placedTokBack := (gTokBack1.battlefield.filter (·.name == "Phase11 Siege Back"))[0]!
  let tokenCopyStatusOk :=
    placedTokCopied.printed.isToken &&
    placedTokCopied.printed.otherFace.all (·.isToken) &&
    placedTokCopied.status.chosenAnchor == some "Mardu" &&
    placedTokCopied.status.prepared &&
    placedTokCopied.status.chosenCardType == some .creature &&
    gTokCopy1.isCreature placedTokCopied &&
    placedTokBack.status.transformed &&
    placedTokBack.printed.name == "Phase11 Siege Back" &&
    placedTokBack.printed.isToken &&
    placedTokBack.printed.otherFace.all (·.isToken) &&
    placedTokBack.status.chosenAnchor == some "Mardu" &&
    placedTokBack.status.prepared
  let gTrigBase := addPermanent miniAfterDraw actBearDef me me
  let trigBear := (gTrigBase.battlefield.filter (·.name == "Event Bear"))[0]!
  let gTrigTs0 := gTrigBase.createEffect
    (.layered (.creaturesControlledBy me) (.abilities {} .all) .untilEndOfTurn)
  let effEid := gTrigTs0.activeEffects.back!.1
  let effPos := gTrigTs0.activeEffects.size - 1
  let effTs := gTrigTs0.effectTimestamp effEid effPos
  let gTrigTs1 := gTrigTs0.putTriggeredAbilityOnStack me (gTrigTs0.object! trigBear.id) (.onEnterDraw 1) "enters"
  let trigStackObj := gTrigTs1.object! gTrigTs1.stack.back!.objectId
  let trigTs := gTrigTs1.objectEntryTimestamp trigStackObj
  let directAbId : ObjectId := ⟨gTrigTs1.nextObjectId⟩
  let gDirectAct := gTrigTs1.record (GameEvent.abilityActivated gTrigTs1.turnNumber directAbId
    (gTrigTs1.snapshot (gTrigTs1.object! trigBear.id)) me (.nonMana none false false false (some 0) false))
  let directActObj := gDirectAct.object! directAbId
  let directActTs := gDirectAct.objectEntryTimestamp directActObj
  let bearBeforeBoastTs := gDirectAct.objectEntryTimestamp (gDirectAct.object! trigBear.id)
  let gAfterBoast := gDirectAct.markBoastUsed (gDirectAct.object! trigBear.id)
  let bearAfterBoastTs := gAfterBoast.objectEntryTimestamp (gAfterBoast.object! trigBear.id)
  let stackAbilityTsOk :=
    effTs.1 == 1 &&
    trigTs.1 == 1 && trigTs.2 > effTs.2 &&
    directActTs.1 == 1 && directActTs.2 > trigTs.2 &&
    bearBeforeBoastTs.1 == 1 && bearAfterBoastTs == bearBeforeBoastTs
  tokenCopyStatusOk &&
  stackAbilityTsOk

end Part1G30

end Mtg.Engine.EventTests
