import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 18 Regressions: live *De-evolve* (can still attack, preserves noncreature subtypes
via `.setAndKeepNoncreatureSubtypes`), `StaticCombatRule.cantBlockMatching`, *Galvanizing Tenor* /
*Martok, Hero of the Empire* Battlefront `upToX` target bounds, *Dominion Infiltration* `chosenX`
bounds, *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling,
mandatory 2nd-mode enforcement on `"Choose two —"` and Teamwork modal spells (plus optional
1-mode decline preservation), *Quark, Humble Proprietor* blocking Treasure additional-cost
sacrifices, *Reconnaissance Partition* counter-removal cost (unambiguous & multi-kind), *Q, Stacking
the Deck* exile-zone grant + activation + casting copy + priority auto-pass (including Suspend),
self-sacrificing & modal `keepUntilEot`, non-boast `exileManaSymbols?`, scoped/emblem
`powerUpActivationLimit`, `interveningIf?` mana triggers, timed/finite `.preventDamage` &
`.preventDamageToPlayer`, and `replayOk` -/
section Phase18Regressions

-- Block 1: Defect #23 — layer/combat, targeting, divided counters, modal & sacrifice casting.
namespace Part28cG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 18 regression guard failed: {label}"

private def fails {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P18 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crElf : CardDef := creature "P18 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

private def crOgre : CardDef := creature "P18 Ogre" (ManaCost.ofGeneric 4) #[.ogre] 4 4

private def foodElfDef : CardDef :=
  { creature "P18 Food Elf" (ManaCost.ofGeneric 3) #[.food, .elf] 5 4 with
    types := #[.artifact, .creature] }

private def gDe0 := addPermanent (addPermanent g0 foodElfDef p0 p0) deEvolve p0 p0

private def hostObj0 := (gDe0.permanentsOf p0).find? (·.name == foodElfDef.name) |>.get!

private def deObj0 := (gDe0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!

private def gDe := gDe0.attachSourceTo deObj0 hostObj0 (cause := some testCause)

private def gDeBlk0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) deEvolve p0 p0) foodElfDef p1 p1) crElf p1 p1

private def p0AtkId := ((gDeBlk0.permanentsOf p0).find? (·.name == crBear.name) |>.get!).id

private def deOnOpp := (gDeBlk0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!

private def oppHost := (gDeBlk0.permanentsOf p1).find? (·.name == foodElfDef.name) |>.get!

private def gDeBlk1 := gDeBlk0.attachSourceTo deOnOpp oppHost (cause := some testCause)

private def gDeOppAtk := mustApply (gDeBlk1.beginStep .declareAttackers) p0 (.declareAttackers #[p0AtkId] (some p1))

-- 2. `StaticCombatRule.cantBlockMatching` evaluated in `canBlock`:
private def redCreature : CardDef := creature "P18 Red Cr" (ManaCost.ofColor .red) #[.goblin] 2 2

private def blueCreature : CardDef := creature "P18 Blue Cr" (ManaCost.ofColor .blue) #[.merfolk] 2 2

private def greenCreature : CardDef := creature "P18 Green Cr" (ManaCost.ofColor .green) #[.elf] 2 2

private def cbmRuleDef : CardDef := {
  name := "P18 CantBlockMatching", types := #[.enchantment],
  staticAbilities := #[.ruleModifying none (.combat (.cantBlockMatching
    (.all #[.hasType .creature, .hasColor (.literal .red)])
    (.all #[.hasType .creature, .hasColor (.literal .blue)])))]
}

private def gCbm0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g0 cbmRuleDef p0 p0)
          blueCreature p0 p0)
        greenCreature p0 p0)
      redCreature p1 p1)
    greenCreature p1 p1

private def blueAtkId := ((gCbm0.permanentsOf p0).find? (·.name == blueCreature.name) |>.get!).id

private def greenAtkId := ((gCbm0.permanentsOf p0).find? (·.name == greenCreature.name) |>.get!).id

private def gCbm := mustApply (gCbm0.beginStep .declareAttackers) p0 (.declareAttackers #[blueAtkId, greenAtkId] (some p1))

-- 3. Live *Galvanizing Tenor* and *Martok, Hero of the Empire* Battlefront `upToX` target bounds:
private def gTen0 :=
  addPermanent
    (addPermanent
      (addPermanent g3 galvanizingTenor p0 p0)
      crBear p1 p1)
    crElf p1 p1

private def tenId := (gTen0.permanentsOf p0).find? (·.name == galvanizingTenor.name) |>.get!.id

private def p1Cr1 := (gTen0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def gTenAtk := mustApply (gTen0.beginStep .declareAttackers) p0 (.declareAttackers #[tenId] (some p1))

private def gTenChosen := mustApply gTenAtk p0 (.target (.permanent p1Cr1))

private def gTenRes := gTenChosen.resolveTop

private def gMar0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent g3 martokHeroOfTheEmpire p0 p0)
        crBear p0 p0)
      crElf p0 p0)
    crOgre p0 p0

private def marBear := (gMar0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def marElf := (gMar0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def marOgre := (gMar0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id

private def gMarAtk := mustApply (gMar0.beginStep .declareAttackers) p0
  (.declareAttackers #[marBear, marElf] none #[some p1, some p2])

private def gMarChosen := mustApply gMarAtk p0 (.targets #[.permanent marBear, .permanent marOgre])

private def gMarRes := gMarChosen.resolveTop

-- 4. Live *Dominion Infiltration* `chosenX` bounds (`X = 2`, `X = 0`, and reversal when < X targets):
private def gDom0 :=
  (insertObject
    (addPermanent
      (addPermanent
        (addPermanent g0 crBear p1 p1)
        crElf p1 p1)
      crOgre p1 p1)
    dominionInfiltration p0 (.hand p0)).addMana p0 (.colored .red) 5 (cause := some testCause)

private def domId := (gDom0.player p0).hand.back!

private def d1 := (gDom0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def d2 := (gDom0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id

private def gDomCast := mustApply gDom0 p0 (.cast domId)

private def gDomX2 := mustApply gDomCast p0 (.chooseX 2)

private def gDomT2 := mustApply gDomX2 p0 (.targets #[.permanent d1, .permanent d2])

private def gDomPaid := mustApply gDomT2 p0 .pay

private def gDomRes := gDomPaid.resolveTop

private def gDomX0 := mustApply gDomCast p0 (.chooseX 0)

private def gDomX0Decl := mustApply gDomX0 p0 .decline

-- With only 1 opponent creature, announcing X = 2 must reverse cleanly instead of accepting 0 targets.
private def gDomFew0 :=
  (insertObject (addPermanent g0 crBear p1 p1) dominionInfiltration p0 (.hand p0)).addMana
    p0 (.colored .red) 5 (cause := some testCause)

private def domFewId := (gDomFew0.player p0).hand.back!

private def gDomFewX2 := mustApply (mustApply gDomFew0 p0 (.cast domFewId)) p0 (.chooseX 2)

-- 5. Live *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling:
private def gPe0 :=
  (insertObject
    (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
    pureEnergy p0 (.hand p0)).addMana p0 (.colored .white) 2 (cause := some testCause)

private def peId := (gPe0.player p0).hand.back!

private def peA := (gPe0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def peB := (gPe0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def gPeCast := mustApply gPe0 p0 (.cast peId)

private def gPeSplit := mustApply (mustApply gPeCast p0 (.divideDamage #[(.permanent peA, 1), (.permanent peB, 1)])) p0 .pay

private def gPeSplitRes := gPeSplit.resolveTop

private def gPeSingle := mustApply (mustApply gPeCast p0 (.target (.permanent peA))) p0 .pay

private def gPeSingleRes := gPeSingle.resolveTop

-- Ruling 1115: target 0 (`peA`) leaves before resolution; target 1 (`peB`) still receives only 1 counter.
private def gPeIll := (gPeSplit.move peA .exile none (cause := some testCause)).1.resolveTop

-- 6. Mandatory 2nd-mode enforcement ("Choose two —" and Teamwork) + optional 1-mode decline preservation:
private def gAus0 :=
  (insertObject g0 austereCommand p0 (.hand p0)).addMana p0 (.colored .white) 6 (cause := some testCause)

private def ausId := (gAus0.player p0).hand.back!

private def gAusM0 := mustApply (mustApply gAus0 p0 (.cast ausId)) p0 (.chooseMode 0)

private def gAusM1 := mustApply gAusM0 p0 (.chooseMode 1)

-- Optional "you may choose two instead" (*Flame of Anor* while controlling a Wizard): 1-mode decline still works!
private def wizDef : CardDef := creature "P18 Wizard" (ManaCost.ofGeneric 2) #[.wizard] 2 2

private def gFla0 :=
  (insertObject
    (addPermanent (addPermanent g0 wizDef p0 p0) crBear p1 p1)
    flameOfAnor p0 (.hand p0))
    |>.addMana p0 (.colored .blue) 2 (cause := some testCause)
    |>.addMana p0 (.colored .red) 1 (cause := some testCause)

private def flaId := (gFla0.player p0).hand.back!

private def gFlaCast := mustApply gFla0 p0 (.cast flaId)

private def gFlaM0 := mustApply gFlaCast p0 (.chooseMode 0)

private def gFlaDecl1 := mustApply gFlaM0 p0 .decline

#guard
  -- 1. Live *De-evolve* (can still attack, cannot block, loses other creature types, keeps noncreature subtypes):
  let salamanderSub : CardSubtype := CardSubtype.ofOracleD "Salamander"
  let hostObj := gDe.object! hostObj0.id
  let oppElfId := ((gDeBlk0.permanentsOf p1).find? (·.name == crElf.name) |>.get!).id
  let deAstKeepsNoncreature : Bool :=
    deEvolve.staticAbilities.any fun
      | .continuous _ _ mod =>
        mod.flatten.any fun
          | .modifyTypes tm => tm.mode == .setAndKeepNoncreatureSubtypes && tm.subtypes == #[salamanderSub]
          | _ => false
      | _ => false
  let deEvolveOk :=
    deAstKeepsNoncreature &&
    gDe.power hostObj == 1 &&
    gDe.toughness hostObj == 4 &&
    gDe.hasSubtype hostObj salamanderSub &&
    gDe.hasSubtype hostObj .food &&
    !gDe.hasSubtype hostObj .elf &&
    gDe.canAttack hostObj &&
    gDeOppAtk.canBlock (gDeOppAtk.object! oppElfId) (gDeOppAtk.object! p0AtkId) &&
    !gDeOppAtk.canBlock (gDeOppAtk.object! oppHost.id) (gDeOppAtk.object! p0AtkId)
  let redBlkId := ((gCbm0.permanentsOf p1).find? (·.name == redCreature.name) |>.get!).id
  let greenBlkId := ((gCbm0.permanentsOf p1).find? (·.name == greenCreature.name) |>.get!).id
  let cantBlockMatchingOk :=
    !gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! blueAtkId) &&
    gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! greenAtkId) &&
    gCbm.canBlock (gCbm.object! greenBlkId) (gCbm.object! blueAtkId)
  mustHold "p18_deEvolve" deEvolveOk &&
  mustHold "p18_cantBlockMatching" cantBlockMatchingOk

#guard
  let p1Cr2 := (gTen0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let tenTrigObj := gTenAtk.objectAwaitingTargets.get!
  let tenorOk :=
    gTenAtk.pending == .chooseTargets p0 &&
    gTenAtk.announcedTargetBounds tenTrigObj == (0, 1) &&
    fails (gTenAtk.apply p0 (.targets #[.permanent p1Cr1, .permanent p1Cr2])) &&
    (gTenRes.object! p1Cr1).status.goaded &&
    !(gTenRes.object! p1Cr2).status.goaded
  let marTrigObj := gMarAtk.objectAwaitingTargets.get!
  let martokOk :=
    gMarAtk.pending == .chooseTargets p0 &&
    gMarAtk.announcedTargetBounds marTrigObj == (0, 2) &&
    fails (gMarAtk.apply p0 (.targets #[.permanent marBear, .permanent marElf, .permanent marOgre])) &&
    (gMarRes.object! marBear).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marOgre).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marElf).status.plusOnePlusOne == 0
  mustHold "p18_tenor" tenorOk &&
  mustHold "p18_martok" martokOk

#guard
  let d3 := (gDom0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let domObjX2 := gDomX2.objectAwaitingTargets.get!
  let domObjX0 := gDomX0.objectAwaitingTargets.get!
  let dominionOk :=
    gDomX2.pending == .chooseTargets p0 &&
    gDomX2.announcedTargetBounds domObjX2 == (2, 2) &&
    fails (gDomX2.apply p0 .decline) &&
    fails (gDomX2.apply p0 (.target (.permanent d1))) &&
    fails (gDomX2.apply p0 (.targets #[.permanent d1, .permanent d2, .permanent d3])) &&
    ((gDomRes.permanentsOf p0).filter (·.printed.isToken)).size == 2 &&
    gDomX0.pending == .chooseTargets p0 &&
    gDomX0.announcedTargetBounds domObjX0 == (0, 0) &&
    fails (gDomX0.apply p0 (.target (.permanent d1))) &&
    gDomX0Decl.pending == .activateManaAbilities p0 &&
    gDomFewX2.proposedSpell.isNone &&
    gDomFewX2.pending == .none &&
    (gDomFewX2.object! domFewId).zone == .hand p0
  mustHold "p18_dominionInfiltration" dominionOk

#guard
  let pureEnergyOk :=
    gPeCast.pending == .chooseTargets p0 &&
    gPeCast.announcingDividedDamage &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 0), (.permanent peB, 2)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 1)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 2), (.permanent peB, 1)])) &&
    (gPeSplitRes.object! peA).status.plusOnePlusOne == 1 &&
    (gPeSplitRes.object! peB).status.plusOnePlusOne == 1 &&
    (gPeSingleRes.object! peA).status.plusOnePlusOne == 2 &&
    (gPeSingleRes.object! peB).status.plusOnePlusOne == 0 &&
    (gPeIll.object! peB).status.plusOnePlusOne == 1
  mustHold "p18_pureEnergy" pureEnergyOk

#guard
  -- Teamwork modal spell: `minModesFor` raises from 1 to 2 when teamwork is announced, and 1-mode decline fails.
  let twThreeModal : CardDef := {
    widowSBite with
    name := "P18 Teamwork Three"
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 1, maxModes := .const 1
          altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 3)
          modes := #[Effect.gainLife 1, Effect.gainLife 2, Effect.gainLife 3]
        }
      }
    }
  }
  let gTw0 :=
    (insertObject (addPermanent g0 crOgre p0 p0) twThreeModal p0 (.hand p0)).addMana
      p0 (.colored .black) 2 (cause := some testCause)
  let twId := (gTw0.player p0).hand.back!
  let twOgreId := (gTw0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gTwCast := mustApply gTw0 p0 (.cast twId)
  let twSpellId := gTwCast.proposedSpell.get!.spellId
  let twMinBefore := gTwCast.minModesFor p0 twThreeModal
  let gTwMode0 := mustApply gTwCast p0 (.chooseMode 0)
  let gTwWithTw :=
    ((gTwMode0.record (GameEvent.announced gTwMode0.turnNumber twSpellId (costs := #[.teamwork #[twOgreId]])
      (cause := some (.costPayment .teamwork p0 (some twSpellId))))).changeProposal (.teamworkPaid true)).change
      (.pending (.chooseMode p0))
  let twMinAfter := gTwWithTw.minModesFor p0 twThreeModal
  let modalEnforceOk :=
    gAusM0.pending == .chooseMode p0 &&
    fails (gAusM0.apply p0 .decline) &&
    gAusM1.pending == .activateManaAbilities p0 &&
    twMinBefore == 1 &&
    twMinAfter == 2 &&
    fails (gTwWithTw.apply p0 .decline) &&
    gFlaCast.maxModesFor p0 flameOfAnor == 2 &&
    gFlaCast.minModesFor p0 flameOfAnor == 1 &&
    gFlaM0.pending == .chooseMode p0 &&
    gFlaDecl1.pending == .chooseTargets p0
  mustHold "p18_modalEnforce" modalEnforceOk

#guard
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  -- 7. Live *Quark, Humble Proprietor* blocking Treasure additional-cost sacrifices:
  let gQk0 :=
    (insertObject
      (insertObject
        (addPermanent (addPermanent (addPermanent g0 quarkHumbleProprietor p0 p0) Game.treasureToken p0 p0) crBear p1 p1)
        improvisedClub p0 (.hand p0))
      stirUpTrouble p0 (.hand p0))
      |>.addMana p0 (.colored .red) 2 (cause := some testCause)
      |>.addMana p0 (.colored .black) 1 (cause := some testCause)
  let qkTreas := (gQk0.permanentsOf p0).find? (·.name == Game.treasureToken.name) |>.get!
  let qkQuark := (gQk0.permanentsOf p0).find? (·.name == quarkHumbleProprietor.name) |>.get!
  let clubId := (gQk0.player p0).hand[0]!
  let stirId := (gQk0.player p0).hand[1]!
  let qkChoicesNoSelf := gQk0.sacrificeCreatureOrArtifactChoices p0 qkQuark.id
  let artOnlyClub : CardDef :=
    fromOracle [
      "P18 Art Sac Spell",
      "{1}{R}",
      "Instant",
      "As an additional cost to cast this spell, sacrifice an artifact.",
      "P18 Art Sac Spell deals 4 damage to any target."
    ]
  let gQkArt := insertObject gQk0 artOnlyClub p0 (.hand p0)
  let artClubId := (gQkArt.player p0).hand.back!
  let artSacOrPay : CardDef :=
    fromOracle [
      "P18 Art Sac Or Pay",
      "{B}",
      "Sorcery",
      "As an additional cost to cast this spell, sacrifice an artifact or pay {4}.",
      "Destroy target creature."
    ]
  let gQkOrPay := insertObject gQk0 artSacOrPay p0 (.hand p0)
  let artOrPayId := (gQkOrPay.player p0).hand.back!
  let gQkOrPayRich := gQkOrPay.addMana p0 .colorless 4 (cause := some testCause)
  -- Casting *Improvised Club* with Quark + Treasure in play: trying to sacrifice Treasure must fail, Quark succeeds!
  let gClubCast := mustApply gQk0 p0 (.cast clubId)
  let gClubTgt := mustApply gClubCast p0 (.target (.player p1))
  let gClubPay := mustApply gClubTgt p0 .pay
  let quarkOk :=
    gQk0.cantSacrificeObject p0 qkTreas &&
    !gQk0.cantSacrificeObject p0 qkQuark &&
    qkChoicesNoSelf.isEmpty &&
    (gQkArt.mandatorySacrificeError? p0 artClubId artOnlyClub).isSome &&
    fails (gQkArt.apply p0 (.cast artClubId)) &&
    !gQkOrPay.canPayAnnouncedAdditionalWith p0 (gQkOrPay.object! artOrPayId)
      (fun _ _ c => (gQkOrPay.player p0).manaPool.canPay c {}) &&
    gQkOrPayRich.canPayAnnouncedAdditionalWith p0 (gQkOrPayRich.object! artOrPayId)
      (fun _ _ c => (gQkOrPayRich.player p0).manaPool.canPay c {}) &&
    fails (gClubPay.apply p0 (.sacrifice qkTreas.id)) &&
    !(fails (gClubPay.apply p0 (.sacrifice qkQuark.id))) &&
    (gQk0.findObject? stirId).isSome
  mustHold "p18_quark" quarkOk &&
  mustHold "p18.block1.replay" (replayOk #[
    gDe, gDeOppAtk, gCbm, gTenRes, gMarRes, gDomRes, gDomX0Decl, gDomFewX2,
    gPeSplitRes, gPeSingleRes, gPeIll, gAusM1, gFlaDecl1, gClubPay
  ])

-- Block 2: Defect #24 — self counter-removal cost, exile-zone activation & priority,
-- ManaAbilities fixes, and timed/finite damage prevention.

end Part28cG5

namespace Part28cG6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 18 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def crBear : CardDef := creature "P18B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  -- 1. Live *Reconnaissance Partition* (`.removeCounters cnt none .self`):
  --    blocked at 0 counters, removes 1 charge counter unambiguously, prompts `.counterKinds` with 2 kinds.
  let gRp0 := addPermanent g0 reconnaissancePartition p0 p0
  let rpId := (gRp0.permanentsOf p0).find? (·.name == reconnaissancePartition.name) |>.get!.id
  let rpAb := (gRp0.activatedAbilitiesOf (gRp0.object! rpId))[0]!
  -- At 0 counters, cannot activate.
  let rpZeroBlocked :=
    !gRp0.canActivate p0 (gRp0.object! rpId) rpAb (idx? := some 0) &&
    fails (gRp0.apply p0 (.activate rpId 0))
  -- Add 2 charge counters -> activates unambiguously (mode 1: draw a card), removes 1 charge counter.
  let gRp2 :=
    insertObject (gRp0.putCountersCore rpId .charge 2 (cause := some testCause)) crBear p0 (.library p0)
  let gRpAct := mustApply gRp2 p0 (.activate rpId 0)
  let gRpDone := mustApply gRpAct p0 (.chooseMode 1)
  let gRpRes := gRpDone.resolveTop
  -- Add a +1/+1 counter alongside the charge counters -> activating opens `.counterKinds` prompt.
  let gRpMix := gRp2.putCountersCore rpId .plusOnePlusOne 1 (cause := some testCause)
  let gRpMixAct := mustApply gRpMix p0 (.activate rpId 0)
  let gRpMixPrompt := mustApply gRpMixAct p0 (.chooseMode 1)
  let gRpMixChosen := mustApply gRpMixPrompt p0 (.chooseMode 0)
  let rpPromptKindsOk : Bool :=
    match gRpMixPrompt.pending with
    | .resolutionChoice q (.payProposalCost sid (.counterKinds _ _ tid kinds _ _)) =>
      q == p0 && sid == rpId && tid == rpId &&
        kinds.contains .charge && kinds.contains .plusOnePlusOne
    | _ => false
  let rpOk :=
    rpZeroBlocked &&
    gRp2.canActivate p0 (gRp2.object! rpId) rpAb (idx? := some 0) &&
    gRpDone.pending == .none &&
    (gRpDone.object! rpId).status.charge == 1 &&
    (gRpDone.object! rpId).status.tapped &&
    (gRpRes.player p0).hand.size == 1 &&
    rpPromptKindsOk &&
    gRpMixChosen.pending == .none &&
    (gRpMixChosen.object! rpId).status.charge + (gRpMixChosen.object! rpId).status.plusOnePlusOne == 2
  mustHold "p18_reconPartition" rpOk &&
  mustHold "p18.block2.replay" (replayOk #[gRpRes]) &&
  mustHold "p18.block2.replay" (replayOk #[gRpMixChosen])

#guard
  let crElf : CardDef := creature "P18B Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  -- 2. Live *Q, Stacking the Deck* exile-zone grant + activation + cast copy + priority auto-pass (incl. Suspend):
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gQ0 :=
    (insertObject
      (insertObject
        (addPermanent (clearLib g0 p0) qStackingTheDeck p0 p0)
        crBear p0 (.library p0))
      crElf p0 (.hand p0))
      |>.addMana p0 (.colored .green) 2 (cause := some testCause)
  let qId := (gQ0.permanentsOf p0).find? (·.name == qStackingTheDeck.name) |>.get!.id
  let handCardId := (gQ0.player p0).hand.back!
  let qTrig := qStackingTheDeck.triggeredAbilities[0]!
  let gQTrig0 := gQ0.applyTriggeredAbility p0 qTrig (some qId)
  let gQTrig :=
    match gQTrig0.pending with
    | .resolveRandom (.shuffleLibrary _) => mustApply gQTrig0 p0 (.supplyOrder #[])
    | _ => gQTrig0
  let qExBear? := (gQTrig.zoneObjects .exile).find? (·.name == crBear.name)
  let qExId := (qExBear?.map (·.id)).getD ⟨0⟩
  let qExAbs := match qExBear? with | some o => gQTrig.activatedAbilitiesOf o | none => #[]
  -- Remove `qId` and give `p0` an uncastable expensive card in hand so ONLY the exiled card's ability gives priority action!
  let bigUnplayable : CardDef := creature "P18B Big" (ManaCost.ofGeneric 9) #[.dragon] 9 9
  let gQPrio :=
    insertObject
      ((emptyHand ((gQTrig.move qId (.graveyard p0) none (cause := some testCause)).1) p0).emptyManaPools)
      bigUnplayable p0 (.hand p0)
  let gQPrioOppTurn := { gQPrio with activePlayer := p1 }
  -- Activate the exiled card's granted ability, exile `handCardId` from hand, resolve, and cast the copy!
  let gQAct0 := mustApply gQTrig p0 (.activate qExId 0)
  let gQAct1 := mustApply gQAct0 p0 (.choosePermanents #[handCardId])
  let gQRes := gQAct1.resolveTop
  let qCopyId :=
    match gQRes.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQCastCopy := mustApply (mustApply gQRes p0 (.cast qCopyId)) p0 .pay
  let gQCopyEntered := gQCastCopy.resolveTop
  -- `hasGameStatePriorityAction` detects affordable Suspend cards in hand (and returns false when unaffordable).
  let gSuspNoMana := insertObject g0 chronomanticEscape p0 (.hand p0)
  let gSuspWithMana := gSuspNoMana.addMana p0 (.colored .white) 3 (cause := some testCause)
  let qAndPriorityOk :=
    qExBear?.isSome &&
    qExAbs.size == 1 &&
    qExAbs[0]!.isFromExile &&
    gQPrio.hasGameStatePriorityAction p0 &&
    !gQPrioOppTurn.hasGameStatePriorityAction p0 &&
    gQAct1.pending == .none &&
    (gQAct1.findObject? handCardId).isNone &&
    (gQAct1.zoneObjects .exile).any (·.name == crElf.name) &&
    gQCopyEntered.pending == .none &&
    (gQCopyEntered.permanentsOf p0).any (·.name == crBear.name) &&
    !gSuspNoMana.hasGameStatePriorityAction p0 &&
    gSuspWithMana.hasGameStatePriorityAction p0
  mustHold "p18_qAndPriority" qAndPriorityOk &&
  mustHold "p18.block2.replay" (replayOk #[gQCopyEntered])

#guard
  -- 3. `ManaAbilities.lean` fixes:
  -- (a) Self-sacrificing and modal `keepUntilEot` mana abilities preserve mana through `emptyManaPools`:
  let sacKeepManaDef : CardDef := {
    name := "P18B Sac Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .player (.addMana .you {
        spec := .sequence #[(.colored .red, .const 2)]
        dontLoseUntilEot := true
      }) }
    }]
  }
  let modalKeepManaDef : CardDef := {
    name := "P18B Modal Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .chooseModes {
        minModes := .const 1, maxModes := .const 1
        modes := #[
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .green, .const 1)]
              dontLoseUntilEot := true
            }) },
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .blue, .const 1)]
              dontLoseUntilEot := false
            }) }
        ]
      } }
    }]
  }
  let gKm0 := addPermanent (addPermanent g0 sacKeepManaDef p0 p0) modalKeepManaDef p0 p0
  let kmSacId := (gKm0.permanentsOf p0).find? (·.name == sacKeepManaDef.name) |>.get!.id
  let kmModId := (gKm0.permanentsOf p0).find? (·.name == modalKeepManaDef.name) |>.get!.id
  let gKm1 := mustApply gKm0 p0 (.activateManaAbility kmSacId 0 #[.colored .red, .colored .red])
  let gKm2 := mustApply gKm1 p0 (.activateManaAbility kmModId 0 #[.colored .green])
  let gKmStep := gKm2.emptyManaPools
  let gKmEot := (gKm2.beginStep .cleanup).emptyManaPools
  let keepUntilEotOk :=
    (gKm1.findObject? kmSacId).isNone &&
    (gKm1.player p0).graveyard.any (fun id => (gKm1.object! id).name == sacKeepManaDef.name) &&
    (gKm2.findObject? kmModId).isNone &&
    (gKm2.player p0).graveyard.any (fun id => (gKm2.object! id).name == modalKeepManaDef.name) &&
    (gKmStep.player p0).manaPool.red == 2 &&
    (gKmStep.player p0).manaPool.green == 1 &&
    (gKmEot.player p0).manaPool.total == 0
  mustHold "p18_keepUntilEot" keepUntilEotOk &&
  mustHold "p18.block2.replay" (replayOk #[gKmStep]) &&
  mustHold "p18.block2.replay" (replayOk #[gKmEot])

#guard
  -- (b) Non-boast `exileManaSymbols?` abilities activate without attacking and do not record `isBoast`:
  let nonBoastAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 15))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := Effect.gainLife 2
    tag? := none
  }
  let nonBoastManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 2))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
    tag? := none
  }
  let nonBoastSrcDef : CardDef := { crBear with name := "P18B NonBoast", activatedAbilities := #[nonBoastAb, nonBoastManaAb] }
  let blackCardDef : CardDef := {
    name := "P18B Black Card"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
    types := #[.sorcery]
  }
  let gNb0 := insertObject (addPermanent g0 nonBoastSrcDef p0 p0) blackCardDef p0 (.graveyard p0)
  let nbId := (gNb0.permanentsOf p0).find? (·.name == nonBoastSrcDef.name) |>.get!.id
  let nbGyId := (gNb0.player p0).graveyard.back!
  let nbPreIdx := gNb0.events.size
  let gNbAct := mustApply gNb0 p0 (.activate nbId 0)
  let gNbPaid := mustApply gNbAct p0 (.choosePermanents #[nbGyId])
  let gNbMana := mustApply gNb0 p0 (.activateManaAbility nbId 0 #[.colored .black] #[nbGyId])
  let nbRecordedBoast : Bool :=
    (gNbPaid.events.extract nbPreIdx gNbPaid.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated _ _ _ (.nonMana _ _ _ isBoast _ _))) => isBoast
      | _ => false
  let nonBoastOk :=
    gNb0.canActivate p0 (gNb0.object! nbId) nonBoastAb (idx? := some 0) &&
    gNbPaid.pending == .none &&
    (gNbPaid.findObject? nbGyId).isNone &&
    (gNbPaid.zoneObjects .exile).any (·.name == blackCardDef.name) &&
    !nbRecordedBoast &&
    (gNbMana.player p0).manaPool.black == 1
  mustHold "p18_nonBoast" nonBoastOk &&
  mustHold "p18.block2.replay" (replayOk #[gNbPaid])

#guard
  -- (c)–(d) `powerUpActivationLimit` scope/emblem & `triggeredTapForManaUnits` `interveningIf?`:
  let heroDef : CardDef := creature "P18B Hero" (ManaCost.ofGeneric 2) #[.hero] 2 2
  let scopedPuDef : CardDef := {
    name := "P18B Hero PU Scope", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasSubtype (.literal .hero), .controlledBy .you] } 1))]
  }
  let emblemPuDef : CardDef := {
    name := "P18B PU Emblem", types := #[],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] } 1))]
  }
  let gPu0 := addPermanent (addPermanent (addPermanent g0 scopedPuDef p0 p0) heroDef p0 p0) crBear p0 p0
  let puHero := (gPu0.permanentsOf p0).find? (·.name == heroDef.name) |>.get!
  let puBear := (gPu0.permanentsOf p0).find? (·.name == crBear.name) |>.get!
  let gPuEmb := insertObject gPu0 emblemPuDef p0 .command
  let powerUpScopeOk :=
    gPu0.powerUpActivationLimit p0 (some puHero) == 2 &&
    gPu0.powerUpActivationLimit p0 (some puBear) == 1 &&
    gPuEmb.powerUpActivationLimit p0 (some puHero) == 3 &&
    gPuEmb.powerUpActivationLimit p0 (some puBear) == 2
  let condTapManaTrig : TriggeredAbility := {
    word := .whenever
    pattern := .activateAbility .you (.hasType .land) (.tappedForMana none)
    interveningIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal .hero) } (.const 1)))
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
  }
  let condManaEnchDef : CardDef := {
    name := "P18B Cond Mana Trig", types := #[.enchantment],
    triggeredAbilities := #[condTapManaTrig]
  }
  let gTmNoHero := addPermanent (addPermanent g0 condManaEnchDef p0 p0) forest p0 p0
  let tmForestNo := (gTmNoHero.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gTmTapNo := mustApply gTmNoHero p0 (.tapForMana tmForestNo (.colored .green))
  let gTmWithHero := addPermanent gTmNoHero heroDef p0 p0
  let gTmTapYes := mustApply gTmWithHero p0 (.tapForMana tmForestNo (.colored .green))
  mustHold "p18_powerUpScope" powerUpScopeOk &&
  mustHold "p18_triggeredManaIf" ((gTmTapNo.player p0).manaPool.green == 1 && (gTmTapYes.player p0).manaPool.green == 2) &&
  mustHold "p18.block2.replay" (replayOk #[gTmTapNo, gTmTapYes])

private def gP18Prev0 := addPermanent (addPermanent g0 crBear p0 p0) crBear p1 p1
private def p18P0BearId := (gP18Prev0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
private def p18P1BearId := (gP18Prev0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
private def p18FinitePerm2Eot : Effect := {
  body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 2))))
}

#guard
  -- 4(a)–(c). Timed `.untilEndOfTurn` and finite 3-damage shields on permanent & player:
  let timedPrevEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn
      (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) none))
  }
  let gPrevTimed := gP18Prev0.applyEffect p0 timedPrevEff #[.permanent p18P1BearId]
  let gPrevBlocked := gPrevTimed.dealDamageToPlayer p0 3 (source := some (gPrevTimed.object! p18P1BearId))
    (cause := some testCause)
  let gPrevAfterEot := gPrevTimed.expireMatching (·.duration.endsAtCleanup)
  let gPrevDeals := gPrevAfterEot.dealDamageToPlayer p0 3 (source := some (gPrevAfterEot.object! p18P1BearId))
    (cause := some testCause)
  let finitePermEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 3))))
  }
  let gFinP0 := gP18Prev0.applyUnifiedAbility p0 finitePermEff #[] (some p18P0BearId)
  let gFinP1 := gFinP0.dealDamageFrom "Shock" (gFinP0.object! p18P0BearId) 2 (cause := some testCause)
  let gFinP2 := gFinP1.dealDamageFrom "Shock" (gFinP1.object! p18P0BearId) 2 (cause := some testCause)
  let gFinP3 := gFinP2.dealDamageFrom "Ping" (gFinP2.object! p18P0BearId) 1 (cause := some testCause)
  let gFinPEot := gFinP1.expireMatching (·.duration.endsAtCleanup)
  let gFinPAfterEot := gFinPEot.dealDamageFrom "Ping" (gFinPEot.object! p18P0BearId) 1 (cause := some testCause)
  let finitePlayerEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you (some (.const 3))))
  }
  let gFinPl0 := gP18Prev0.applyEffect p0 finitePlayerEff #[]
  let gFinPl1 := gFinPl0.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl2 := gFinPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl3 := gFinPl2.dealDamageToPlayer p0 2 (cause := some testCause)
  let ok :=
    (gPrevBlocked.player p0).life == (gP18Prev0.player p0).life &&
    (gPrevDeals.player p0).life == (gP18Prev0.player p0).life - 3 &&
    (gFinP1.object! p18P0BearId).status.damage == 0 &&
    (gFinP2.object! p18P0BearId).status.damage == 1 &&
    (gFinP3.object! p18P0BearId).status.damage == 2 &&
    (gFinPAfterEot.object! p18P0BearId).status.damage == 1 &&
    (gFinPl1.player p0).life == (gP18Prev0.player p0).life &&
    (gFinPl2.player p0).life == (gP18Prev0.player p0).life - 1 &&
    (gFinPl3.player p0).life == (gP18Prev0.player p0).life - 3
  mustHold "p18_preventDamageBasic" ok &&
  mustHold "p18.block2.replay" (replayOk #[gPrevBlocked, gPrevDeals, gFinP3, gFinPAfterEot, gFinPl3])

#guard
  -- 4(d)–(f). CR 616.1 choice between competing prevention & damage-multiplication effects:
  let finitePerm2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamage .self (some (.const 2))))
  }
  let gTwoSh0 := gP18Prev0.applyUnifiedAbility p0 p18FinitePerm2Eot #[] (some p18P0BearId)
  let eotShieldEid := gTwoSh0.activeEffects.back!.1
  let gTwoSh1 := gTwoSh0.applyUnifiedAbility p0 finitePerm2Perm #[] (some p18P0BearId)
  let permShieldEid := gTwoSh1.activeEffects.back!.1
  let gTwoShPrompt := gTwoSh1.dealDamageFrom "Shock" (gTwoSh1.object! p18P0BearId) 2 (cause := some testCause)
  let (twoShPromptOk, idEotSh?, idPermSh?) :=
    match gTwoShPrompt.pending with
    | .chooseReplacement chooser choices =>
      let eotId? := choices.find? (fun (c : ReplacementId) => c.effectId == some eotShieldEid)
      let permId? := choices.find? (fun (c : ReplacementId) => c.effectId == some permShieldEid)
      (chooser == p0 && choices.size == 2 && eotId?.isSome && permId?.isSome, eotId?, permId?)
    | _ => (false, none, none)
  let gPickEot1 :=
    match idEotSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickEot2 := (gPickEot1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickEot1.object! p18P0BearId) 2 (cause := some testCause)
  let gPickPerm1 :=
    match idPermSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickPerm2 := (gPickPerm1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickPerm1.object! p18P0BearId) 2 (cause := some testCause)
  let finitePl2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamageToPlayer .you (some (.const 2))))
  }
  let preventAllPlEot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you none))
  }
  let gMixPl0 := gP18Prev0.applyEffect p0 finitePl2Perm #[]
  let finPlEid := gMixPl0.activeEffects.back!.1
  let gMixPl1 := gMixPl0.applyEffect p0 preventAllPlEot #[]
  let gMixPlPrompt := gMixPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let (mixPlPromptOk, idFinPl?, idAllPl?) :=
    match gMixPlPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some finPlEid)
      let allId? := choices.find? (fun (c : ReplacementId) => c.kind == .preventAllDamageToPlayer && c.effectId.isNone)
      (chooser == p0 && choices.size == 2 && finId?.isSome && allId?.isSome, finId?, allId?)
    | _ => (false, none, none)
  let gMixPickAll :=
    match idAllPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickAllAfter := (gMixPickAll.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMixPickFin :=
    match idFinPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickFinAfter := (gMixPickFin.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMulSh0 := gP18Prev0.applyUnifiedAbility p0 p18FinitePerm2Eot #[] (some p18P0BearId)
  let mulFinEid := gMulSh0.activeEffects.back!.1
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some p18P1BearId }
  let gMulSh1 := gMulSh0.createEffect (.replacement {
    id := idMulDmg
    source := some p18P1BearId
    controller := some p1
    affectedPlayer := p0
    kind := .multiplyDamage none 2
  }) (cause := some testCause)
  let gMulPrompt := gMulSh1.dealDamageFrom "Bolt" (gMulSh1.object! p18P0BearId) 3 (cause := some testCause)
  let (mulPromptOk, idMulFin?) :=
    match gMulPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some mulFinEid)
      (chooser == p0 && choices.size == 2 && finId?.isSome && choices.contains idMulDmg, finId?)
    | _ => (false, none)
  let gMulPickFin :=
    match idMulFin? with
    | some cid => mustApply gMulPrompt p0 (.chooseReplacement cid)
    | none => gMulPrompt
  let gMulPickMul := mustApply gMulPrompt p0 (.chooseReplacement idMulDmg)
  let ok :=
    twoShPromptOk &&
    (gPickEot1.object! p18P0BearId).status.damage == 0 &&
    (gPickEot2.object! p18P0BearId).status.damage == 0 &&
    (gPickPerm1.object! p18P0BearId).status.damage == 0 &&
    (gPickPerm2.object! p18P0BearId).status.damage == 2 &&
    mixPlPromptOk &&
    (gMixPickAllAfter.player p0).life == (gP18Prev0.player p0).life &&
    (gMixPickFinAfter.player p0).life == (gP18Prev0.player p0).life - 2 &&
    mulPromptOk &&
    (gMulPickFin.object! p18P0BearId).status.damage == 2 &&
    (gMulPickMul.object! p18P0BearId).status.damage == 4
  mustHold "p18_preventDamageCr616" ok &&
  mustHold "p18.block2.replay" (replayOk #[gPickEot2, gPickPerm2, gMixPickAllAfter, gMixPickFinAfter, gMulPickFin, gMulPickMul])

end Part28cG6


end Phase18Regressions

/-! ### Phase 19: Live-Catalog Silent Parser Drops, Trigger `eventAmount`, & CR 608.2c Regressions -/
section Phase19Regressions

namespace Part28cG7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def bear : CardDef := creature "P19 Bear" ManaCost.empty #[.bear] 2 2

private def boltDef : CardDef := {
  name := "P19 Bolt", manaCost := ManaCost.ofColor .red, types := #[.instant]
  spellAbility := some { effect := { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 1 } }
}

private def plainsDef : CardDef := { name := "P19 Plains", types := #[.land], subtypes := #[.plains] }

private def p2Cd : PlayerId := ⟨2⟩
private def gCd0 : Game :=
  let g3 := g0.change (.addPlayer { id := p2Cd, name := "P19 Third" })
  let g :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.cloakAndDaggerEntwined p0 p0)
      bear p1 p1) (creature "P19 P2Bear" ManaCost.empty #[.bear] 2 2) p2Cd p2Cd)
      (creature "P19 P0Bear" ManaCost.empty #[.bear] 2 2) p0 p0
  insertObject (insertObject g boltDef p1 (.hand p1)) plainsDef p1 (.hand p1)
private def cdId := (gCd0.permanentsOf p0).find? (·.name == Catalog.cloakAndDaggerEntwined.name) |>.get!.id
private def p1BearId := (gCd0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
private def p1BoltId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
private def cdAb := Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!

#guard
  -- 1(a)–(c). Live `Catalog.cloakAndDaggerEntwined`: target legality, hand/creature exile & return, decline.
  let p2BearId := (gCd0.permanentsOf p2Cd).find? (·.name == "P19 P2Bear") |>.get!.id
  let p0BearId := (gCd0.permanentsOf p0).find? (·.name == "P19 P0Bear") |>.get!.id
  let p1PlainsId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Plains")) |>.get!
  let cdSpec := cdAb.effect.targets
  let slot1ForP1 := gCd0.legalTargetsForSlot p0 cdSpec.slots[1]! (some cdId) none #[#[.player p1]]
  let gCdPrompt := gCd0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCands :=
    match gCdPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdExHand := mustApply gCdPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdRetHand := (gCdExHand.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdExCrea := mustApply gCdPrompt p0 (.choosePermanents #[p1BearId])
  let gCdRetCrea := (gCdExCrea.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdDecline := mustApply gCdPrompt p0 .decline
  let ok :=
    slot1ForP1.contains (.permanent p1BearId) &&
    !slot1ForP1.contains (.permanent p2BearId) &&
    !slot1ForP1.contains (.permanent p0BearId) &&
    cdCands.contains p1BoltId && cdCands.contains p1BearId && !cdCands.contains p1PlainsId &&
    gCdExHand.pending == .none &&
    (gCdExHand.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    (gCdRetHand.player p1).hand.any (fun id => (gCdRetHand.findObject? id).any (·.name == "P19 Bolt")) &&
    gCdExCrea.pending == .none &&
    (gCdExCrea.followMovedToZone? p1BearId (· == .exile)).isSome &&
    (gCdRetCrea.permanentsOf p1).any (·.name == "P19 Bear") &&
    gCdDecline.pending == .none &&
    (gCdDecline.player p1).hand.contains p1BoltId &&
    (gCdDecline.findObject? p1BearId).any (·.isOnBattlefield)
  mustHold "p19_cloakAndDaggerNormal" ok &&
  mustHold "p19.replay" (replayOk #[gCdRetHand, gCdRetCrea, gCdDecline])

#guard
  -- 1(d)–(f). Live `Catalog.cloakAndDaggerEntwined` Rulings 485, 556, and 577.
  let gCdLeft0 := (gCd0.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdLeftRes := gCdLeft0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let gCdCtrl0 := gCd0.createEffect (.layered (.objects #[p1BearId]) (.control p2Cd) .indefinite) (cause := some testCause)
  let gCdCtrlPrompt := gCdCtrl0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCtrlCands :=
    match gCdCtrlPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdCtrlDone := mustApply gCdCtrlPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdHex0 := gCd0.createEffect (.playerRule p1 (.hexproof none) .untilEndOfTurn) (cause := some testCause)
  let gCdHexPreRev := gCdHex0.events.size
  let gCdHexPrompt := gCdHex0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdHexCands :=
    match gCdHexPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let cdHexRevealed := (gCdHexPrompt.events.extract gCdHexPreRev gCdHexPrompt.events.size).any fun e =>
    match e.change with | .rules (.player (.revealed _ _)) => true | _ => false
  let gCdHexDone := mustApply gCdHexPrompt p0 (.choosePermanents #[p1BearId])
  let ok :=
    gCdLeftRes.pending == .none &&
    (gCdLeftRes.player p1).hand.contains p1BoltId &&
    (gCdLeftRes.findObject? p1BearId).any (·.isOnBattlefield) &&
    (gCdLeftRes.log.any (·.contains "reveals their hand")) &&
    cdCtrlCands == #[p1BoltId] &&
    (gCdCtrlDone.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    !cdHexRevealed &&
    cdHexCands == #[p1BearId] &&
    (gCdHexDone.followMovedToZone? p1BearId (· == .exile)).isSome
  mustHold "p19_cloakAndDaggerRulings" ok &&
  mustHold "p19.replay" (replayOk #[gCdLeftRes, gCdCtrlDone, gCdHexDone])

#guard
  -- 2. Live `Catalog.namorTheSubMariner`:
  --    2-blue noncreature spell -> 2 Merfolk tokens; red noncreature spell -> no trigger;
  --    blue creature spell -> no trigger; countering the blue spell still resolves Namor's trigger (Ruling 612).
  let blue2Spell : CardDef := {
    name := "P19 Blue2", manaCost := { symbols := #[.colored .blue, .colored .blue] }, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let blueCrea : CardDef := creature "P19 BlueCrea" { symbols := #[.colored .blue, .colored .blue] } #[.merfolk] 2 2
  let redSpell : CardDef := {
    name := "P19 Red1", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gNamBase := addPermanent g0 Catalog.namorTheSubMariner p0 p0
  let gNamBlue0 :=
    (insertObject gNamBase blue2Spell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamBlueCast := mustApply (mustApply gNamBlue0 p0 (.cast (gNamBlue0.player p0).hand.back!)) p0 .pay
  -- Stack has [blue2Spell, Namor trigger]. Resolve Namor trigger first (normal):
  let gNamBlueRes := mustApply (mustApply gNamBlueCast p0 .pass) p1 .pass
  let namBlueToks := (gNamBlueRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Ruling 612: counter blue2Spell while Namor trigger is still on stack -> Namor trigger STILL creates 2 Merfolk!
  let blueSpellStackId := gNamBlueCast.stack[0]!.objectId
  let gNamCountered := gNamBlueCast.counterStackSpell blueSpellStackId
  let gNamCounteredRes := mustApply (mustApply gNamCountered p0 .pass) p1 .pass
  let namCounteredToks := (gNamCounteredRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Non-blue noncreature spell -> does NOT trigger Namor!
  let gNamRed0 :=
    (insertObject gNamBase redSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gNamRedCast := mustApply (mustApply gNamRed0 p0 (.cast (gNamRed0.player p0).hand.back!)) p0 .pay
  -- Blue creature spell -> does NOT trigger Namor!
  let gNamCrea0 :=
    (insertObject gNamBase blueCrea p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamCreaCast := mustApply (mustApply gNamCrea0 p0 (.cast (gNamCrea0.player p0).hand.back!)) p0 .pay
  let namorOk :=
    gNamBlueCast.stack.size == 2 &&
    namBlueToks.size == 2 &&
    namCounteredToks.size == 2 &&
    gNamRedCast.stack.size == 1 &&
    gNamCreaCast.stack.size == 1
  mustHold "p19_namor" namorOk &&
  mustHold "p19.replay" (replayOk #[gNamBlueRes]) &&
  mustHold "p19.replay" (replayOk #[gNamCounteredRes])

#guard
  -- 3. Live `Catalog.occultEpiphany`:
  --    (a) X = 3: draws enchantment/sorcery/instant, discards 2 creatures + 1 land -> creates 2 Spirits (not 3, not 5!).
  --    (b) Ruling 992: X = 2 discarding artifact creature + legendary instant -> creates 3 Spirits (artifact, creature, instant).
  let enchDef : CardDef := { name := "P19 Ench", types := #[.enchantment] }
  let sorcDef : CardDef := { name := "P19 Sorc", types := #[.sorcery] }
  let instDef : CardDef := { name := "P19 Inst", types := #[.instant] }
  let artCreaDef : CardDef := {
    name := "P19 ArtCrea", types := #[.artifact, .creature], subtypes := #[.construct]
    power := some (.fixed 1), toughness := some (.fixed 1)
  }
  let legInstDef : CardDef := {
    name := "P19 LegInst", supertypes := #[.legendary], types := #[.instant]
  }
  let gOcc0 := emptyLibrary g0 p0
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 enchDef p0 (.library p0)) sorcDef p0 (.library p0)) instDef p0 (.library p0)
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 bear p0 (.hand p0)) bear p0 (.hand p0)) plainsDef p0 (.hand p0)
  let gOcc0 := insertObject gOcc0 Catalog.occultEpiphany p0 (.hand p0)
  let occId := (gOcc0.player p0).hand.back!
  let gOcc0 := gOcc0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let gOccCast := mustApply (mustApply (mustApply gOcc0 p0 (.cast occId)) p0 (.chooseX 3)) p0 .pay
  let gOccDisc0 := mustApply (mustApply gOccCast p0 .pass) p1 .pass
  -- Discard the 2 Bears + 1 Plains (2 distinct card types: creature, land) while keeping the 3 drawn spells!
  let occDiscIds := (gOccDisc0.player p0).hand.filter fun id =>
    (gOccDisc0.findObject? id).any (fun o => o.name == "P19 Bear" || o.name == "P19 Plains")
  let gOccDone := Id.run do
    let mut g := gOccDisc0
    for cid in occDiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occSpirits := (gOccDone.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  -- (b) Ruling 992: artifact creature + legendary instant -> 3 distinct card types (artifact, creature, instant)
  let gOcc2_0 := emptyLibrary g0 p0
  let gOcc2_0 := insertObject (insertObject gOcc2_0 plainsDef p0 (.library p0)) plainsDef p0 (.library p0)
  let gOcc2_0 := insertObject (insertObject gOcc2_0 artCreaDef p0 (.hand p0)) legInstDef p0 (.hand p0)
  let gOcc2_0 := insertObject gOcc2_0 Catalog.occultEpiphany p0 (.hand p0)
  let occ2Id := (gOcc2_0.player p0).hand.back!
  let gOcc2_0 := gOcc2_0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }])
  let gOcc2Cast := mustApply (mustApply (mustApply gOcc2_0 p0 (.cast occ2Id)) p0 (.chooseX 2)) p0 .pay
  let gOcc2Disc0 := mustApply (mustApply gOcc2Cast p0 .pass) p1 .pass
  let occ2DiscIds := (gOcc2Disc0.player p0).hand.filter fun id =>
    (gOcc2Disc0.findObject? id).any (fun o => o.name == "P19 ArtCrea" || o.name == "P19 LegInst")
  let gOcc2Done := Id.run do
    let mut g := gOcc2Disc0
    for cid in occ2DiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occ2Spirits := (gOcc2Done.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  let occultEpiphanyOk :=
    occDiscIds.size == 3 &&
    gOccDone.pending == .none &&
    occSpirits.size == 2 &&
    occ2DiscIds.size == 2 &&
    gOcc2Done.pending == .none &&
    occ2Spirits.size == 3
  mustHold "p19_occultEpiphany" occultEpiphanyOk &&
  mustHold "p19.replay" (replayOk #[gOccDone]) &&
  mustHold "p19.replay" (replayOk #[gOcc2Done])

#guard
  -- 4. Live `Catalog.ironFistLivingWeapon` & `Catalog.redHulk`: `"any other target"` rejects self-target.
  let gIf0 := addPermanent (addPermanent g0 Catalog.ironFistLivingWeapon p0 p0) bear p1 p1
  let ifId := (gIf0.permanentsOf p0).find? (·.name == Catalog.ironFistLivingWeapon.name) |>.get!.id
  let ifOppBearId := (gIf0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let pumpSpell : CardDef := {
    name := "P19 Pump", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .creature, body := Instruction.pump (.target 0) (.const 1) (.const 1) } }
  }
  let gIf1 :=
    (insertObject gIf0 pumpSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gIfCast := mustApply (mustApply (mustApply gIf1 p0 (.cast (gIf1.player p0).hand.back!)) p0 (.target (.permanent ifId))) p0 .pay
  -- Resolve Iron Fist's cast trigger (grants tap ability until EOT)
  let gIfGranted := mustApply (mustApply gIfCast p0 .pass) p1 .pass
  let ifGrantedAb? := (gIfGranted.activatedAbilitiesOf (gIfGranted.object! ifId))[0]?
  let ifLegalTargets :=
    match ifGrantedAb? with
    | some ab => gIfGranted.legalTargets p0 ab.effect (some ifId)
    | none => #[]
  -- Red Hulk: Enrage puts +1/+1 counter and queues reflexive trigger rejecting Red Hulk itself!
  let gRh0 := addPermanent (addPermanent g0 Catalog.redHulk p0 p0) bear p1 p1
  let rhId := (gRh0.permanentsOf p0).find? (·.name == Catalog.redHulk.name) |>.get!.id
  let rhOppBearId := (gRh0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let gRhDmg := gRh0.withBatch (some testCause) fun g =>
    g.dealDamageFrom "Ping" (g.object! rhId) 1 (cause := some testCause)
  let gRhTrig := gRhDmg.receivePriority p0
  let gRhRefl := mustApply (mustApply gRhTrig p0 .pass) p1 .pass
  let rhReflEntry? := gRhRefl.stack.back?
  let rhLegalTargets :=
    match rhReflEntry?.bind (fun se => gRhRefl.findObject? se.objectId) with
    | some obj => gRhRefl.legalProposedTargets p0 obj
    | none => #[]
  let gRhDone := mustApply (mustApply (mustApply gRhRefl p0 (.target (.player p1))) p0 .pass) p1 .pass
  let selfTargetRejectOk :=
    ifGrantedAb?.isSome &&
    !ifLegalTargets.contains (.permanent ifId) &&
    ifLegalTargets.contains (.permanent ifOppBearId) &&
    ifLegalTargets.contains (.player p1) &&
    !rhLegalTargets.contains (.permanent rhId) &&
    rhLegalTargets.contains (.permanent rhOppBearId) &&
    rhLegalTargets.contains (.player p1) &&
    (gRhDone.player p1).life == (gRh0.player p1).life - 1
  -- 5. Live `Catalog.saltVampire`:
  --    Empty / lands-only opponent hand -> accepting does NOT make opponent draw;
  --    opponent with nonland card -> exiles nonland card AND opponent draws 1.
  let svAb := Catalog.saltVampire.triggeredAbilities[0]!
  let gSvLand0 := insertObject (addPermanent g0 Catalog.saltVampire p0 p0) plainsDef p1 (.hand p1)
  let svId1 := (gSvLand0.permanentsOf p0).find? (·.name == Catalog.saltVampire.name) |>.get!.id
  let gSvLand1 := gSvLand0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvLandDone :=
    match gSvLand1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvLand1 q .accept
    | _ => gSvLand1
  let gSvNonland0 := insertObject gSvLand0 boltDef p1 (.hand p1)
  let svBoltId := (gSvNonland0.player p1).hand.find? (fun id => (gSvNonland0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let gSvNl1 := gSvNonland0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvNl2 :=
    match gSvNl1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvNl1 q .accept
    | _ => gSvNl1
  let gSvNlDone :=
    match gSvNl2.pending with
    | .resolutionChoice q (.chooseObjects ..) => mustApply gSvNl2 q (.choosePermanents #[svBoltId])
    | _ => gSvNl2
  let saltVampireOk :=
    gSvLandDone.pending == .none &&
    (gSvLandDone.player p1).hand.size == 1 &&
    gSvNlDone.pending == .none &&
    (gSvNlDone.followMovedToZone? svBoltId (· == .exile)).isSome &&
    (gSvNlDone.player p1).hand.size == 2
  mustHold "p19_selfTargetReject" selfTargetRejectOk &&
  mustHold "p19.replay" (replayOk #[gIfGranted]) &&
  mustHold "p19.replay" (replayOk #[gRhDone]) &&
  mustHold "p19_saltVampire" saltVampireOk &&
  mustHold "p19.replay" (replayOk #[gSvLandDone]) &&
  mustHold "p19.replay" (replayOk #[gSvNlDone])

#guard
  -- 6. Live Plan enchantment (`Catalog.doomReignsSupreme`) CR 608.2c order:
  --    life loss and life gain RulesEvents precede the `.put .plan` counter RulesEvent.
  let gPlan0 := addPermanent g0 Catalog.doomReignsSupreme p0 p0
  let planId := (gPlan0.permanentsOf p0).find? (·.name == Catalog.doomReignsSupreme.name) |>.get!.id
  let planAb := Catalog.doomReignsSupreme.triggeredAbilities[0]!
  let prePlanEvs := gPlan0.events.size
  let gPlanRes := gPlan0.applyTriggeredAbility p0 planAb (some planId) #[]
  let planSlice := gPlanRes.events.extract prePlanEvs gPlanRes.events.size
  let loseIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let gainIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.gained ..)) => true | _ => false
  let planCtrIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.permanent (.counters _ .plan (.put 1) _)) => true | _ => false
  let planOrderOk :=
    match loseIdx?, gainIdx?, planCtrIdx? with
    | some li, some gi, some pi =>
      li < pi && gi < pi &&
      (gPlanRes.object! planId).status.counterCount .plan == 1 &&
      (gPlanRes.player p1).life == (gPlan0.player p1).life - 1 &&
      (gPlanRes.player p0).life == (gPlan0.player p0).life + 1
    | _, _, _ => false
  mustHold "p19_planOrder" planOrderOk &&
  mustHold "p19.replay" (replayOk #[gPlanRes])

end Part28cG7


end Phase19Regressions

end Mtg.Engine.EventTests
