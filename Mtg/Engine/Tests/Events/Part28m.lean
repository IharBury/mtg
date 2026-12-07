import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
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


/-! ### Phase 21: Live-Catalog Silent Parser Drops, `Effect.beneficialHint` Inversion & `CombatQueries` Delegation -/
section Phase21Regressions

-- Block 1: Live Hawkeye, Night Nurse, Commander Spock, Rules of Acquisition (Modes 1 & 2),
-- Jace Multiverse Architect, and Winter Tormented Loner.
namespace Part28dG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 1. Live `Catalog.hawkeyeMasterMarksman`:
  --    (a) Declining `{1}` queues NO reflexive trigger.
  --    (b) Paying `{1}` twice queues the CR 603.12 reflexive modal trigger with `maxModes = 2`;
  --        choosing Net (mode 0) + Explosive (mode 1) stops oppBear blocking & deals 2 to p1.
  let gHawk0 :=
    (addPermanent (addPermanent g0 Catalog.hawkeyeMasterMarksman p0 p0) bear22 p1 p1).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }, { mana := .colored .red }])
  let hawkId := (gHawk0.permanentsOf p0).find? (·.name == Catalog.hawkeyeMasterMarksman.name) |>.get!.id
  let hawkOppBearId := (gHawk0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let hawkAb := Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]!
  let gHawkPrompt := gHawk0.applyTriggeredAbility p0 hawkAb (some hawkId)
  let gHawkDeclined := mustApply gHawkPrompt p0 .decline
  let gHawkPaid2 := mustApply gHawkPrompt p0 (.chooseMode 2)
  let gHawkModes := mustApply (mustApply gHawkPaid2 p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHawkTgts := mustApply (mustApply gHawkModes p0 (.target (.permanent hawkOppBearId))) p0 (.target (.player p1))
  let gHawkDone := mustApply (mustApply gHawkTgts p0 .pass) p1 .pass
  let hawkeyeOk :=
    gHawkDeclined.pending == .none &&
    gHawkDeclined.stack.isEmpty &&
    (gHawkDeclined.player p0).manaPool.red == 2 &&
    (gHawkDone.player p0).manaPool.red == 0 &&
    gHawkDone.cantBlockUntilEot (gHawkDone.object! hawkOppBearId) &&
    (gHawkDone.player p1).life == (gHawk0.player p1).life - 2
  -- 2. Live `Catalog.nightNurseHealerOfHeroes`:
  --    Only permanent cards put into your graveyard from anywhere THIS turn are legal targets
  --    (card discarded/moved from hand this turn is legal; card put into graveyard on a prior turn is rejected).
  let gNnTurn1 := insertObject g0 bear22 p0 (.graveyard p0)
  let nnOldId := (gNnTurn1.player p0).graveyard.back!
  let gNnTurn2 := insertObject gNnTurn1.startNextTurnAndBegin.startNextTurnAndBegin bearB p0 (.hand p0)
  let nnHandId := (gNnTurn2.player p0).hand.back!
  let (gNnMoved, nnFreshId) := gNnTurn2.move nnHandId (.graveyard p0) none (cause := some testCause)
  let gNnEnter0 := insertObject gNnMoved Catalog.nightNurseHealerOfHeroes p0 (.hand p0)
  let nnHandCardId := (gNnEnter0.player p0).hand.back!
  let (gNnEntered, _) := gNnEnter0.move nnHandCardId .battlefield (some p0) (cause := some testCause)
  let gNnPrompt := gNnEntered.receivePriority p0
  let nnOldRejected :=
    match gNnPrompt.apply p0 (.target (.card nnOldId)) with
    | .error _ => true
    | .ok _ => false
  let gNnChosen := mustApply gNnPrompt p0 (.target (.card nnFreshId))
  let gNnDone := mustApply (mustApply gNnChosen p0 .pass) p1 .pass
  let nightNurseOk :=
    gNnPrompt.pending == .chooseTargets p0 &&
    nnOldRejected &&
    gNnDone.pending == .none &&
    (gNnDone.player p0).hand.any (fun id => (gNnDone.object! id).name == "P21 BearB") &&
    (gNnDone.player p0).graveyard.any (fun id => (gNnDone.object! id).name == "P21 Bear")
  -- 3. Live `Catalog.commanderSpock`:
  --    (a) Nonland revealed (MV 2, 0 lands controlled) stays on top -> final `ifCond` sees it on top -> draws it!
  --    (b) Land revealed and put onto battlefield tapped -> no longer on top -> does NOT draw a card!
  let spockAb := Catalog.commanderSpock.triggeredAbilities[0]!
  let gSpNon0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) bear22 p0 (.library p0)
  let spNonId := (gSpNon0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpNonDone := gSpNon0.applyTriggeredAbility p0 spockAb (some spNonId)
  let gSpLand0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) forest p0 (.library p0)
  let spLandId := (gSpLand0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpLandPrompt := gSpLand0.applyTriggeredAbility p0 spockAb (some spLandId)
  let gSpLandDone := mustApply gSpLandPrompt p0 .accept
  let spockOk :=
    gSpNonDone.pending == .none &&
    (gSpNonDone.player p0).hand.size == (gSpNon0.player p0).hand.size + 1 &&
    (gSpNonDone.player p0).hand.any (fun id => (gSpNonDone.object! id).name == "P21 Bear") &&
    gSpLandDone.pending == .none &&
    (gSpLandDone.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    (gSpLandDone.player p0).hand.size == (gSpLand0.player p0).hand.size
  mustHold "p21_hawkeye" hawkeyeOk &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDeclined]) &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDone]) &&
  mustHold "p21_nightNurse" nightNurseOk &&
  mustHold "p21.block1.replay" (replayOk #[gNnDone]) &&
  mustHold "p21_spock" spockOk &&
  mustHold "p21.block1.replay" (replayOk #[gSpNonDone]) &&
  mustHold "p21.block1.replay" (replayOk #[gSpLandDone])

#guard
  -- 4. Live `Catalog.rulesOfAcquisition`:
  --    (a) Mode 1: p0 steals p1's nonland permanent AND p1 (the prior controller) draws 3 cards, p0 draws 0!
  --    (b) Mode 2 (both legal): p1 steals p0's nonland permanent AND p0 draws 3 cards!
  --    (c) Mode 2 (permanent leaves before resolution -> illegal): p1 gains no control AND p0 draws 0 (Ruling 1171)!
  let gRoaBase :=
    (insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
      Catalog.rulesOfAcquisition p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .blue }, { mana := .colored .blue },
        { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let roaMyBearId := (gRoaBase.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let roaOppBearId := (gRoaBase.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let roaCardId := (gRoaBase.player p0).hand.back!
  let roaP0Hand0 := (gRoaBase.player p0).hand.size - 1
  let roaP1Hand0 := (gRoaBase.player p1).hand.size
  -- Mode 1
  let gRoaM1Cast :=
    mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 0)) p0 (.target (.permanent roaOppBearId))) p0 .pay
  let gRoaM1Done := mustApply (mustApply gRoaM1Cast p0 .pass) p1 .pass
  -- Mode 2 (legal)
  let gRoaM2Cast :=
    mustApply (mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 1)) p0 (.target (.player p1))) p0 (.target (.permanent roaMyBearId))) p0 .pay
  let gRoaM2Done := mustApply (mustApply gRoaM2Cast p0 .pass) p1 .pass
  -- Mode 2 (permanent removed before resolution)
  let (gRoaM2Gone, _) := gRoaM2Cast.move roaMyBearId (.exile) none (cause := some testCause)
  let gRoaM2Fail := mustApply (mustApply gRoaM2Gone p0 .pass) p1 .pass
  let rulesOfAcqOk :=
    gRoaM1Done.controlledBy (gRoaM1Done.object! roaOppBearId) p0 &&
    (gRoaM1Done.player p1).hand.size == roaP1Hand0 + 3 &&
    (gRoaM1Done.player p0).hand.size == roaP0Hand0 &&
    gRoaM2Done.controlledBy (gRoaM2Done.object! roaMyBearId) p1 &&
    (gRoaM2Done.player p0).hand.size == roaP0Hand0 + 3 &&
    (gRoaM2Fail.player p0).hand.size == roaP0Hand0
  mustHold "p21_rulesOfAcq" rulesOfAcqOk &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM1Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Fail])

#guard
  -- 5. Live `Catalog.jaceMultiverseArchitect`:
  --    Declining `{2}` stops p1's creatures from attacking Jaces p0 controls ONLY—NOT p0
  --    and NOT a non-Jace planeswalker p0 controls! Also verified for static & one-shot `.cantAttackPlayer ... false`.
  let nonJacePwDef : CardDef := {
    name := "P21 NonJace Walker", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 4
  }
  let gJace0 :=
    addPermanent
      (insertObject
        (insertObject g0.startNextTurnAndBegin Catalog.jaceMultiverseArchitect p0 .battlefield (some p0)
          { counters := #[(.loyalty, 4)] })
        nonJacePwDef p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
      bear22 p1 p1
  let jaceId := (gJace0.permanentsOf p0).find? (·.name == Catalog.jaceMultiverseArchitect.name) |>.get!.id
  let otherPwId := (gJace0.permanentsOf p0).find? (·.name == "P21 NonJace Walker") |>.get!.id
  let jaceOppBearId := (gJace0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let gJacePrompt := gJace0.applyTriggeredAbility p0 Catalog.jaceMultiverseArchitect.triggeredAbilities[0]! (some jaceId)
  let gJaceDecl := mustApply gJacePrompt p1 .decline
  let staticJaceGuardDef : CardDef := {
    name := "P21 Jace Ward", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))
    ]
  }
  let gStaticJace := addPermanent gJace0 staticJaceGuardDef p0 p0
  let chandraOnlyEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .chandra), .hasType .planeswalker])) false)))
  }
  let jaceNounPhraseEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer
        (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
        .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false)))
  }
  let youOrChandraEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer (.hasType .creature) .you
        (some (.all #[.hasSubtype (.literal .chandra), .controlledBy .you])) true)))
  }
  let gChandraRule0 := gJace0.applyUnified p0 chandraOnlyEff #[]
  let gChandraRule := addPermanent gChandraRule0 bearB p1 p1
  let chandraLateBearId := (gChandraRule.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let gJaceNpRule := gJace0.applyUnified p0 jaceNounPhraseEff #[]
  let gYouOrChandra0 := gJace0.applyUnified p0 youOrChandraEff #[]
  let gYouOrChandra := addPermanent gYouOrChandra0 bearB p1 p1
  let yocLateBearId := (gYouOrChandra.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let jaceOk :=
    !gJaceDecl.creatureCantAttackDest (gJaceDecl.object! jaceOppBearId) p0 false none &&
    !gJaceDecl.cantAttackJace p1 (gJaceDecl.object! otherPwId) &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceId) &&
    gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! jaceId) &&
    !gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! otherPwId) &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 false none &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! otherPwId)) &&
    gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! jaceId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 false none &&
    !gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! jaceId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! otherPwId))
  mustHold "p21_jace" jaceOk &&
  mustHold "p21.block1.replay" (replayOk #[gJaceDecl]) &&
  mustHold "p21.block1.replay" (replayOk #[gJaceNpRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gChandraRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gYouOrChandra])

#guard
  -- 6. Live `Catalog.winterTormentedLoner`:
  --    Sacrificing a creature on ETB queues a CR 603.12 reflexive trigger onto the stack (leaving
  --    opponent's creature alive during the priority window) before resolving to force opponent sacrifice!
  let gWin0 := insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
    Catalog.winterTormentedLoner p0 (.hand p0)
  let winHandId := (gWin0.player p0).hand.back!
  let winSacId := (gWin0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let winOppSacId := (gWin0.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let (gWinEntered, _) := gWin0.move winHandId .battlefield (some p0) (cause := some testCause)
  let gWinStack := gWinEntered.receivePriority p0
  let gWinPrompt := mustApply (mustApply gWinStack p0 .pass) p1 .pass
  let gWinAfterSac := mustApply gWinPrompt p0 (.choosePermanents #[winSacId])
  let gWinReflRes := mustApply (mustApply gWinAfterSac p0 .pass) p1 .pass
  let gWinDone := mustApply gWinReflRes p1 (.choosePermanents #[winOppSacId])
  let winterOk :=
    gWinAfterSac.pending == .none &&
    gWinAfterSac.stack.size == 1 &&
    (gWinAfterSac.permanentsOf p1).any (·.name == "P21 BearB") &&
    gWinDone.pending == .none &&
    gWinDone.stack.isEmpty &&
    !(gWinDone.permanentsOf p1).any (·.name == "P21 BearB")
  mustHold "p21_winter" winterOk &&
  mustHold "p21.block1.replay" (replayOk #[gWinAfterSac]) &&
  mustHold "p21.block1.replay" (replayOk #[gWinDone])

end Part28dG3

-- Block 2: Live Ant-Man's Army, Super Hero Civil War Ch. III, Windcrag Siege stacking,
-- Extrapolate the Impossible (2p + 3p interactive opponent choice), `Effect.beneficialHint` / Agent
-- own-creature targeting on 4 live cards, and `isLandwalkUnblockable` via `EvalExpr`.
namespace Part28dG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 7. Live `Catalog.antManSArmy`:
  --    ETB trigger stacks WITHOUT prompting at trigger announcement (CR 603.3c);
  --    mode choice happens ON RESOLUTION (CR 608.2d), creating the chosen Treasure token.
  let gAnt0 := insertObject g0 Catalog.antManSArmy p0 (.hand p0)
  let antHandId := (gAnt0.player p0).hand.back!
  let (gAntEntered, _) := gAnt0.move antHandId .battlefield (some p0) (cause := some testCause)
  let gAntStacked := gAntEntered.receivePriority p0
  let gAntResPrompt := mustApply (mustApply gAntStacked p0 .pass) p1 .pass
  let gAntDone := mustApply gAntResPrompt p0 (.chooseMode 1)
  let antManOk :=
    gAntStacked.pending == .none &&
    gAntStacked.stack.size == 1 &&
    (match gAntResPrompt.pending with
     | .resolutionChoice q (.chooseOption (.mode ..)) => q == p0
     | _ => false) &&
    gAntDone.pending == .none &&
    (gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .treasure) &&
    !(gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .food)
  -- 8. Live `Catalog.theSuperHeroCivilWar` Chapter III:
  --    `.distinct` cross-slot constraint rejects targeting the same creature twice and accepts two distinct creatures.
  let gCw0 :=
    addPermanent
      (addPermanent
        (insertObject g0 Catalog.theSuperHeroCivilWar p0 .battlefield (some p0) { counters := #[(.lore, 2)] })
        bear22 p0 p0)
      bearB p0 p0
  let cwSagaId := (gCw0.permanentsOf p0).find? (·.name == Catalog.theSuperHeroCivilWar.name) |>.get!.id
  let cwBear1Id := (gCw0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let cwBear2Id := (gCw0.permanentsOf p0).find? (·.name == "P21 BearB") |>.get!.id
  let gCwLore3 := gCw0.withBatch (some testCause) fun g =>
    g.recordPutCounters cwSagaId .lore 1 (some p0) (cause := some testCause)
  let gCwTrigger := gCwLore3.receivePriority p0
  let gCwSlot0 := mustApply gCwTrigger p0 (.target (.permanent cwBear1Id))
  let cwSelfFightRejected :=
    match gCwSlot0.apply p0 (.target (.permanent cwBear1Id)) with
    | .error _ => true
    | .ok _ => false
  let gCwSlot1 := mustApply gCwSlot0 p0 (.target (.permanent cwBear2Id))
  let civilWarOk :=
    gCwTrigger.pending == .chooseTargets p0 &&
    cwSelfFightRejected &&
    gCwSlot1.pending == .none &&
    gCwSlot1.stack.size == 1
  -- 9. Live `Catalog.windcragSiege`:
  --    0 copies -> 1 attack trigger; 1 copy on Mardu -> 2 triggers;
  --    2 copies on Mardu -> 3 triggers (proving additive stacking rather than `.any` cap).
  let atkTrigDef : CardDef := {
    creature "P21 AttackHealer" ManaCost.empty #[.soldier] 2 2 with
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
  }
  let addMarduSiege (g : Game) : Game :=
    let g1 := insertObject g Catalog.windcragSiege p0 (.hand p0)
    let cid := (g1.player p0).hand.back!
    let (g2, _) := g1.putOntoBattlefield cid p0 (cause := some testCause)
    mustApply g2 p0 (.chooseMode 0)
  let runAttack (g : Game) : Nat :=
    let gComb := g.beginStep .declareAttackers
    let atkId := (gComb.permanentsOf p0).find? (·.name == "P21 AttackHealer") |>.get!.id
    let gAtk := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    gAtk.stack.size
  let gWsBase := addPermanent g0 atkTrigDef p0 p0
  let gWsOne := addMarduSiege gWsBase
  let gWsTwo := addMarduSiege gWsOne
  let windcragOk :=
    runAttack gWsBase == 1 &&
    runAttack gWsOne == 2 &&
    runAttack gWsTwo == 3
  mustHold "p21_antMan" antManOk &&
  mustHold "p21.block2.replay" (replayOk #[gAntDone]) &&
  mustHold "p21_civilWar" civilWarOk &&
  mustHold "p21.block2.replay" (replayOk #[gCwSlot1]) &&
  mustHold "p21_windcrag" windcragOk &&
  mustHold "p21.block2.replay" (replayOk #[gWsTwo])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := (g0.change (.addPlayer { id := p2, name := "Liliana" }))
  -- 10. Live `Catalog.extrapolateTheImpossible`:
  --     (a) 2-player: prompts sole opponent `p1` directly.
  --     (b) 3-player: prompts `p0` to choose an opponent (`#[p1, p2]`), and picking `p2` prompts `p2`!
  let castExtrap (gBase : Game) : Game :=
    let g1 :=
      (insertObject (insertObject (insertObject gBase hillGiant p0 (.outside p0))
        crawWurm p0 (.outside p0)) Catalog.extrapolateTheImpossible p0 (.hand p0)).record
        (GameEvent.manaAdded gBase.turnNumber p0 #[{ mana := .colored .black }, { mana := .colorless }])
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply (mustApply g1 p0 (.cast cid)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    let gRes := if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
    let outIds := (gRes.objects.filter (·.zone == .outside p0)).map (·.id)
    mustApply gRes p0 (.choosePermanents outIds)
  let gEx2OppPrompt := castExtrap g0
  let ex2Ids := match gEx2OppPrompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p1 then ids else #[]
    | _ => #[]
  let gEx2Done := mustApply gEx2OppPrompt p1 (.choosePermanents (ex2Ids.extract 0 1))
  let gEx3PickOpp := castExtrap g3
  let gEx3P2Prompt := mustApply gEx3PickOpp p0 (.chooseMode 1)
  let ex3P2Ids := match gEx3P2Prompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p2 then ids else #[]
    | _ => #[]
  let gEx3Done := mustApply gEx3P2Prompt p2 (.choosePermanents (ex3P2Ids.extract 1 2))
  let extrapolateOk :=
    ex2Ids.size == 2 &&
    (gEx2Done.player p0).hand.any (fun id => (gEx2Done.object! id).name == hillGiant.name) &&
    (match gEx3PickOpp.pending with
     | .resolutionChoice q (.chooseOption (.player ps ..)) => q == p0 && ps == #[p1, p2]
     | _ => false) &&
    ex3P2Ids.size == 2 &&
    (gEx3Done.player p0).hand.any (fun id => (gEx3Done.object! id).name == crawWurm.name)
  -- 11. Live `Effect.beneficialHint` & `Agent.choose` own-creature targeting on live
  --     `academicAscent`, `rampartHunter`, `tethermagesAdvantage`, and `smaugsFury`.
  let gAgentBoard := addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1
  let agMyBearId := (gAgentBoard.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let agentTargetsOwn (card : CardDef) (mana : Array ManaUnit) : Bool :=
    let g1 := (insertObject gAgentBoard card p0 (.hand p0)).record (GameEvent.manaAdded g0.turnNumber p0 mana)
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply g1 p0 (.cast cid)
    match Agent.choose gCast p0 with
    | some (.target (.permanent oid)) => oid == agMyBearId
    | _ => false
  let gRhBoard := insertObject gAgentBoard Catalog.rampartHunter p0 (.hand p0)
  let rhHandId := (gRhBoard.player p0).hand.back!
  let (gRhEntered, _) := gRhBoard.move rhHandId .battlefield (some p0) (cause := some testCause)
  let gRhPrompt := gRhEntered.receivePriority p0
  let rhChoice := Agent.choose gRhPrompt p0
  let rhPicksOwn :=
    match rhChoice with
    | some (.target (.permanent oid)) => (gRhPrompt.findObject? oid).any (fun o => gRhPrompt.controlledBy o p0)
    | _ => false
  let beneficialAgentOk :=
    Catalog.academicAscent.spellEffect.any (·.targetPreference == .own) &&
    Catalog.rampartHunter.triggeredAbilities[0]!.effect.targetPreference == .own &&
    Catalog.tethermagesAdvantage.spellEffect.any (·.targetPreference == .own) &&
    Catalog.smaugsFury.spellEffect.any (·.targetPreference == .own) &&
    agentTargetsOwn Catalog.academicAscent #[{ mana := .colored .white }, { mana := .colorless }] &&
    agentTargetsOwn Catalog.tethermagesAdvantage #[{ mana := .colored .green }] &&
    agentTargetsOwn Catalog.smaugsFury #[{ mana := .colored .red }, { mana := .colorless }] &&
    rhPicksOwn
  mustHold "p21_extrapolate" extrapolateOk &&
  mustHold "p21.block2.replay" (replayOk #[gEx2Done]) &&
  mustHold "p21.block2.replay" (replayOk #[gEx3Done]) &&
  mustHold "p21_beneficialAgent" beneficialAgentOk

#guard
  -- 12. `Game.isLandwalkUnblockable` delegated to `EvalExpr`:
  --     evaluates arbitrary land predicates (nonbasic landwalk & tapped landwalk).
  let nonbasicWalkDef : CardDef := {
    creature "P21 NonbasicWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])]
  }
  let tappedWalkDef : CardDef := {
    creature "P21 TappedWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .tapped true])]
  }
  let nonbasicLandDef : CardDef := { name := "P21 NonbasicLand", types := #[.land] }
  let gLwBasic := addPermanent (addPermanent (addPermanent g0 nonbasicWalkDef p0 p0) tappedWalkDef p0 p0) forest p1 p1
  let lwNbId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 NonbasicWalker") |>.get!.id
  let lwTapId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 TappedWalker") |>.get!.id
  let lwForId := (gLwBasic.permanentsOf p1).find? (·.name == forest.name) |>.get!.id
  let gLwNonbasic := addPermanent gLwBasic nonbasicLandDef p1 p1
  let gLwTapped := gLwBasic.record (GameEvent.tapped gLwBasic.turnNumber (gLwBasic.snapshot (gLwBasic.object! lwForId)) (cause := testCause))
  let landwalkOk :=
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwNbId) p1 &&
    gLwNonbasic.isLandwalkUnblockable (gLwNonbasic.object! lwNbId) p1 &&
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwTapId) p1 &&
    gLwTapped.isLandwalkUnblockable (gLwTapped.object! lwTapId) p1
  mustHold "p21_landwalk" landwalkOk &&
  mustHold "p21.block2.replay" (replayOk #[gLwTapped])

end Part28dG4

end Phase21Regressions

/-! ### Phase 22: Live-catalog interpreter, resolution, retargeting, `ManaSolver`, and reversal fixes
(Mister Hyde Mode 2 untargeted + multi-kind counter removal, Sylvia Tilly compound `.optional` cost,
Khan Noonien Singh non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI controller,
Cloak and Dagger cross-slot retargeting legality, Forsaken Monument reachability,
`ProposalReversal` `linkedObjects` remapping, Countersculpt interactive behold,
non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner) -/
section Phase22Regressions

-- Block 1 (Tests 1–5): Mister Hyde Mode 2, Sylvia Tilly compound cost, Khan Noonien Singh
-- non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI, and Cloak & Dagger cross-slot retargeting.
namespace Part28dG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P22 BearA" ManaCost.empty #[.bear] 2 2

private def bearB : CardDef := creature "P22 BearB" ManaCost.empty #[.bear] 2 2

#guard
  -- 1. Live `Catalog.misterHydeMonsterWithin` Mode 2:
  --    (a) 1 creature with 1 counter kind -> auto-removes counter and draws a card;
  --    (b) 1 creature with 2 counter kinds (`+1/+1` + `shield`) -> opens `.counterModify`,
  --        rejects `.decline`, and choosing `.shield` removes only shield and draws;
  --    (c) 2 creatures -> opens `.chooseObjects`, rejects `.decline`, picking multi-kind creature
  --        opens `.counterModify`, choosing `.shield` removes only shield and draws.
  let runHydeMode2 (gBase : Game) : Game :=
    let gWithLib := insertObject gBase forest p0 (.library p0)
    let gUpk := gWithLib.beginStep .upkeep
    let gMode := mustApply gUpk p0 (.chooseMode 1)
    mustApply (mustApply gMode p0 .pass) p1 .pass
  let gHyde1Base :=
    addPermanent
      (addPermanent g0 Catalog.misterHydeMonsterWithin p0 p0)
      bearA p0 p0
  let hBear1Id := (gHyde1Base.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gHyde1 := gHyde1Base.recordPutCounters hBear1Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde1Done := runHydeMode2 gHyde1
  let gHydeMulti :=
    gHyde1.recordPutCounters hBear1Id .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gHydeMultiPrompt := runHydeMode2 gHydeMulti
  let hydeMultiKinds :=
    match gHydeMultiPrompt.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let hydeMultiDeclineErr :=
    match gHydeMultiPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let shieldIdx1 := (hydeMultiKinds.findIdx? (· == .shield)).getD 99
  let gHydeMultiDone := mustApply gHydeMultiPrompt p0 (.chooseMode shieldIdx1)
  let gHyde2Base := addPermanent gHydeMulti bearB p0 p0
  let hBear2Id := (gHyde2Base.permanentsOf p0).find? (·.name == "P22 BearB") |>.get!.id
  let gHyde2 := gHyde2Base.recordPutCounters hBear2Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde2PickObj := runHydeMode2 gHyde2
  let hyde2DeclineErr :=
    match gHyde2PickObj.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gHyde2PickKind := mustApply gHyde2PickObj p0 (.choosePermanents #[hBear1Id])
  let hyde2Kinds :=
    match gHyde2PickKind.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let shieldIdx2 := (hyde2Kinds.findIdx? (· == .shield)).getD 99
  let gHyde2Done := mustApply gHyde2PickKind p0 (.chooseMode shieldIdx2)
  let hydeOk :=
    gHyde1Done.pending == .none &&
    (gHyde1Done.object! hBear1Id).status.plusOnePlusOne == 0 &&
    (gHyde1Done.player p0).hand.size == 1 &&
    hydeMultiKinds.size == 2 &&
    hydeMultiDeclineErr &&
    gHydeMultiDone.pending == .none &&
    (gHydeMultiDone.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHydeMultiDone.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHydeMultiDone.player p0).hand.size == 1 &&
    (match gHyde2PickObj.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, .. }) =>
       q == p0 && cs.contains hBear1Id && cs.contains hBear2Id
     | _ => false) &&
    hyde2DeclineErr &&
    hyde2Kinds.size == 2 &&
    gHyde2Done.pending == .none &&
    (gHyde2Done.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHyde2Done.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.object! hBear2Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.player p0).hand.size == 1
  mustHold "p22_hyde" hydeOk &&
  mustHold "p22.block1.replay" (replayOk #[gHyde1Done]) &&
  mustHold "p22.block1.replay" (replayOk #[gHydeMultiDone]) &&
  mustHold "p22.block1.replay" (replayOk #[gHyde2Done])

#guard
  -- 2. Live `Catalog.sylviaTillyJoyOfDiscovery` compound `.optional` (`{1}` + exile card from GY):
  --    (a) With `{1}` in pool and 0 GY cards: `.accept` errors and leaves `{1}` unspent; `.decline` resolves cleanly.
  --    (b) With `{1}` in pool and a GY card: `.accept` pays `{1}` and opens non-declinable `.chooseObjects`
  --        (rejects `.decline`), choosing the GY card exiles it and triggers reflexive `+1/+1` counter ability.
  let gSylBase :=
    (addPermanent (addPermanent g0 Catalog.sylviaTillyJoyOfDiscovery p0 p0) bearA p0 p0).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sylBearId := (gSylBase.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gSylEmptyPrompt :=
    let gComb := gSylBase.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let sylEmptyAcceptErr :=
    match gSylEmptyPrompt.apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gSylEmptyDeclined := mustApply gSylEmptyPrompt p0 .decline
  let gSylWithGy := insertObject gSylBase forest p0 (.graveyard p0)
  let sylGyId := (gSylWithGy.player p0).graveyard.back!
  let gSylGyPrompt :=
    let gComb := gSylWithGy.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let gSylAfterMana := mustApply gSylGyPrompt p0 .accept
  let sylExileDeclineErr :=
    match gSylAfterMana.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gSylExiled := mustApply gSylAfterMana p0 (.choosePermanents #[sylGyId])
  let gSylTargeted := mustApply gSylExiled p0 (.target (.permanent sylBearId))
  let gSylDone := mustApply (mustApply gSylTargeted p0 .pass) p1 .pass
  let sylviaOk :=
    (match gSylEmptyPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    sylEmptyAcceptErr &&
    (gSylEmptyPrompt.player p0).manaPool.total == 1 &&
    gSylEmptyDeclined.pending == .none &&
    (gSylEmptyDeclined.player p0).manaPool.total == 1 &&
    (match gSylAfterMana.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p0 && cs == #[sylGyId]
     | _ => false) &&
    (gSylAfterMana.player p0).manaPool.total == 0 &&
    sylExileDeclineErr &&
    (gSylExiled.player p0).graveyard.isEmpty &&
    gSylExiled.objects.any (fun o => o.zone == .exile && o.name == forest.name) &&
    gSylExiled.pending == .chooseTargets p0 &&
    gSylDone.pending == .none &&
    (gSylDone.object! sylBearId).status.plusOnePlusOne == 1
  mustHold "p22_sylvia" sylviaOk &&
  mustHold "p22.block1.replay" (replayOk #[gSylEmptyDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gSylDone])

#guard
  -- 3. Live `Catalog.khanNoonienSingh` non-mana `.unlessPays` (`.or` sacrifice nonland or discard):
  --    (a) With a nonland permanent and hand card: opens `.chooseObjects` (not `.chooseBool`),
  --        sacrificing nonland prevents 3 life loss, discarding prevents 3 life loss, declining loses 3 life,
  --        and `Agent.choose` pays rather than declining.
  --    (b) With only a land and empty hand: resolves immediately and `p1` loses 3 life without prompting.
  let triggerKhan (gBase : Game) : Game :=
    let gH := insertObject gBase Catalog.khanNoonienSingh p0 (.hand p0)
    let kId := (gH.player p0).hand.back!
    let (gEnt, _) := gH.putOntoBattlefield kId p0 (cause := some testCause)
    let gTrig := gEnt.receivePriority p0
    mustApply (mustApply gTrig p0 .pass) p1 .pass
  let gKhanFullBase := insertObject (addPermanent g0 bearB p1 p1) forest p1 (.hand p1)
  let kBearId := (gKhanFullBase.permanentsOf p1).find? (·.name == "P22 BearB") |>.get!.id
  let kHandId := (gKhanFullBase.player p1).hand.back!
  let gKhanPrompt := triggerKhan gKhanFullBase
  let gKhanSac := mustApply gKhanPrompt p1 (.choosePermanents #[kBearId])
  let gKhanDisc := mustApply gKhanPrompt p1 (.choosePermanents #[kHandId])
  let gKhanDecl := mustApply gKhanPrompt p1 .decline
  let khanAgentPays :=
    match Agent.choose gKhanPrompt p1 with
    | some (.choosePermanents ids) => ids.size == 1 && (ids[0]! == kBearId || ids[0]! == kHandId)
    | _ => false
  let gKhanUnpayableBase := addPermanent g0 forest p1 p1
  let gKhanUnpayableDone := triggerKhan gKhanUnpayableBase
  let khanOk :=
    (match gKhanPrompt.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p1 && cs.contains kBearId && cs.contains kHandId
     | _ => false) &&
    gKhanSac.pending == .none &&
    (gKhanSac.player p1).life == 20 &&
    (gKhanSac.permanentsOf p1).isEmpty &&
    gKhanDisc.pending == .none &&
    (gKhanDisc.player p1).life == 20 &&
    (gKhanDisc.player p1).hand.isEmpty &&
    gKhanDecl.pending == .none &&
    (gKhanDecl.player p1).life == 17 &&
    khanAgentPays &&
    gKhanUnpayableDone.pending == .none &&
    (gKhanUnpayableDone.player p1).life == 17
  -- 4. Live `Catalog.aIMScientists` self-connive LKI (CR 701.50a):
  --    `p0` enters `aIMScientists` (ETB trigger controlled by `p0`), `p1` gains control of it,
  --    then it dies before resolution -> `p1` (the LKI controller, not `p0`) draws 1 and discards 1.
  let gConn0 :=
    insertObject (insertObject (insertObject g0 forest p0 (.library p0)) forest p1 (.library p1))
      Catalog.aIMScientists p0 (.hand p0)
  let aimHandId := (gConn0.player p0).hand.back!
  let (gConnEnt, _) := gConn0.putOntoBattlefield aimHandId p0 (cause := some testCause)
  let aimBfId := (gConnEnt.permanentsOf p0).find? (·.name == Catalog.aIMScientists.name) |>.get!.id
  let gConnTrig := gConnEnt.receivePriority p0
  let gConnStolen := gConnTrig.createEffect
    (.layered (.objects #[aimBfId]) (.control p1) .indefinite) (cause := some testCause)
  let (gConnDied, _) := gConnStolen.move aimBfId (.graveyard p0) (cause := some testCause)
  let gConnRes := mustApply (mustApply gConnDied p0 .pass) p1 .pass
  let conniveLkiOk :=
    (gConnRes.player p0).hand.isEmpty &&
    (gConnRes.player p1).hand.size == 1 &&
    gConnRes.conniveSource.isSome &&
    (match gConnRes.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1
     | _ => false)
  mustHold "p22_khan" khanOk &&
  mustHold "p22.block1.replay" (replayOk #[gKhanSac]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDisc]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDecl]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanUnpayableDone]) &&
  mustHold "p22_conniveLki" conniveLkiOk &&
  mustHold "p22.block1.replay" (replayOk #[gConnRes])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  -- 5. Live `Catalog.cloakAndDaggerEntwined` cross-slot retargeting legality (CR 115.7d / 707.10c):
  --    3-player game: ETB trigger targets `(p1, p1Bear)`.
  --    `validTargetArrayForEntry (allowUnchangedIllegal := true)` rejects `(p2, p1Bear)` and accepts `(p2, p2Bear)`;
  --    interactive `offerSpellRetarget` changing slot 0 to `p2` rejects `p1Bear`, reverts to `(p1, p1Bear)` on
  --    declining slot 1, and updates to `(p2, p2Bear)` on choosing `p2Bear`.
  let gCd0 :=
    insertObject
      (addPermanent (addPermanent g3 bearA p1 p1) bearB p2 p2)
      Catalog.cloakAndDaggerEntwined p0 (.hand p0)
  let cdP1BearId := (gCd0.permanentsOf p1).find? (·.name == "P22 BearA") |>.get!.id
  let cdP2BearId := (gCd0.permanentsOf p2).find? (·.name == "P22 BearB") |>.get!.id
  let cdHandId := (gCd0.player p0).hand.back!
  let (gCdEnt, _) := gCd0.putOntoBattlefield cdHandId p0 (cause := some testCause)
  let gCdT0 := gCdEnt.receivePriority p0
  let gCdT1 := mustApply gCdT0 p0 (.target (.player p1))
  let gCdStacked := mustApply gCdT1 p0 (.target (.permanent cdP1BearId))
  let cdEntry := gCdStacked.stack[0]!
  let cdObj := gCdStacked.object! cdEntry.objectId
  let cdSpec := gCdStacked.targetSpecOf cdObj
  let cdOrigValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p1, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdCrossSlotInvalid := !gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdNewPairValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP2BearId] (allowUnchangedIllegal := true)
  let gCdRetStrict0 := gCdStacked.beginResolutionChoice p0
    (.retargetStackObjects #[cdEntry.objectId] 0 cdEntry.targets (strictErrors := true))
    "Choose new targets for the copy"
  let gCdRetSlot1 := mustApply gCdRetStrict0 p0 (.chooseMode p2.idx)
  let cdRetRejectsP1Bear :=
    match gCdRetSlot1.apply p0 (.choosePermanents #[cdP1BearId]) with
    | .error _ => true
    | .ok _ => false
  let gCdRetDeclined := mustApply gCdRetSlot1 p0 .decline
  let gCdRetUpdated := mustApply gCdRetSlot1 p0 (.choosePermanents #[cdP2BearId])
  let gCdOffer0 := gCdStacked.offerSpellRetarget p0 cdEntry.objectId 0
  let gCdOfferUpdated := mustApply (mustApply gCdOffer0 p0 (.chooseMode p2.idx)) p0 (.choosePermanents #[cdP2BearId])
  let cloakRetargetOk :=
    cdOrigValid &&
    cdCrossSlotInvalid &&
    cdNewPairValid &&
    cdRetRejectsP1Bear &&
    gCdRetDeclined.pending == .none &&
    gCdRetDeclined.stack[0]!.targets == #[Target.player p1, Target.permanent cdP1BearId] &&
    gCdRetUpdated.pending == .none &&
    gCdRetUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId] &&
    gCdOfferUpdated.pending == .none &&
    gCdOfferUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId]
  mustHold "p22_cloakRetarget" cloakRetargetOk &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetUpdated])

end Part28dG5

end Phase22Regressions

end Mtg.Engine.EventTests
