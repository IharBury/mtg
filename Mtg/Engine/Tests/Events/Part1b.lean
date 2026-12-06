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
-- 1. Peer static abilities preserved under `hasCwStaticEff && !needStaticsTs`
#guard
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
  gCw.hasTrample (gCw.object! peerBear.id) &&
    (gCw.staticAbilities (gCw.object! lord.id)).contains (.creaturesYouControlHave #[Keyword.trample]) &&
    (gCw.staticAbilities (gCw.object! lord.id)).contains .noMaximumHandSize &&
    !gCwPhased.hasTrample (gCwPhased.object! peerBear.id) &&
    gGrantPeer.hasTrample grantBear

-- 2. `untilSourceLeaves` vs `whileSourceOnBattlefield` across phasing
#guard
  let opp : PlayerId := ⟨1⟩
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
#guard
  let opp : PlayerId := ⟨1⟩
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
  gTxt.colors (gTxt.object! u.id) == ColorSet.singleton .blue &&
    gTxt.protectedFrom (gTxt.object! u.id) (gTxt.object! rSrc.id) &&
    !gTxt.protectedFrom (gTxt.object! u.id) (gTxt.object! bSrc.id) &&
    gTxt.triggeredAbilities (gTxt.object! u.id) == #[.onCastColorScry .red 2] &&
    gTxt.colors (gTxt.object! crit.id) == ColorSet.singleton .black &&
    critTargets.contains (.permanent wSrc.id) &&
    critTargets.contains (.permanent rSrc.id) &&
    !critTargets.contains (.permanent bSrc.id)

end Mtg.Engine.EventTests
