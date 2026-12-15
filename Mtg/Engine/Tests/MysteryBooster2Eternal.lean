import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2Eternal
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Mystery Booster 2: Convention Edition Eternal (EB2) gameplay and mechanic tests

Exercises all 3 official Gatherer EB2 cards end-to-end:
- **`Mardu Outrider`** (`{1}{B}{B}`, `5/5` Orc Warrior): mandatory additional
  discard casting cost (`CR 601.2h` / `118.3`) — rejected when it is the only
  card in hand, discards a chosen card when another card is available, and keeps
  the discarded card in the graveyard even if the spell is countered on the stack.
- **`Goblin Gang Leader`** (`{2}{R}{R}`, `2/2` Goblin Warrior): enters triggered
  ability creating two `1/1` red Goblin creature tokens (`CR 111.1` / `603.6a`),
  still creating both tokens even if destroyed while its ETB trigger is on the
  stack (`CR 113.7a`).
- **`Velukan Dragon`** (`{5}{R}{R}`, `5/5` Dragon with Flying): flying evasion,
  `"Whenever this creature attacks or blocks, roll a six-sided die. This creature
  gets +X/+0 until end of turn, where X is the result minus 1."` (`CR 706` /
  `611.2c`) across deterministic d6 results (`1` → `+0/+0`, `4` → `+3/+0`,
  `6` → `+5/+0`), both attacking and blocking triggers, combat damage, cleanup
  expiry (`CR 514.2`), mid-stack removal (`CR 113.7a` / `609.3`), and
  `Game.replayEvents` determinism.
- **`Agent.choose`**: cleanly plays EB2 cards.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests

private def eb2Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfEb2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def applyRawEb2 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

private def passBothRawEb2 (g : Game) : Game :=
  let g1 := applyRawEb2 g (g.rawActor.getD ⟨0⟩) .pass
  applyRawEb2 g1 (g1.rawActor.getD ⟨0⟩) .pass

private def isErrEb2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def testCounterEb2 : CardDef :=
  fromOracle [
    "Counter EB2 Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testMurderEb2 : CardDef :=
  fromOracle [
    "Murder EB2 Test",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testBigFlyerEb2 : CardDef :=
  fromOracle [
    "Sky Golem EB2 Test",
    "{5}",
    "Artifact Creature — Golem",
    "4/8",
    "Flying"
  ]

/-! ### `Mardu Outrider` -/

#guard
  -- Branch A: Cannot cast Mardu Outrider when it is the only card in hand (CR 601.2h / 118.3).
  let gEmpty := withBlackMana (addToHand eb2Main marduOutrider ⟨0⟩) ⟨0⟩ 3
  let moEmpty := handCardNamed gEmpty ⟨0⟩ "Mardu Outrider"
  let blockedWhenAlone := isErrEb2 (gEmpty.apply ⟨0⟩ (.cast moEmpty.id))
  -- Branch B: With 2 other cards in hand, casting Mardu Outrider pays {1}{B}{B} + discards chosen card
  -- and puts a 5/5 black Orc Warrior onto the battlefield.
  let gCast0 := withBlackMana (addToHand (addToHand (addToHand eb2Main marduOutrider ⟨0⟩) swamp ⟨0⟩) plains ⟨0⟩) ⟨0⟩ 3
  let moB := handCardNamed gCast0 ⟨0⟩ "Mardu Outrider"
  let swB := handCardNamed gCast0 ⟨0⟩ "Swamp"
  let gCastP := mustApply (mustApply gCast0 ⟨0⟩ (.cast moB.id)) ⟨0⟩ .pay
  let gCastDone := Idle.settle (match gCastP.pending with
    | .resolutionChoice p _ => mustApply gCastP p (.discard swB.id)
    | _ => gCastP) 50
  let moBf := namedPermanent gCastDone "Mardu Outrider"
  let castOk := onBattlefield gCastDone "Mardu Outrider" &&
    gCastDone.power moBf == 5 && gCastDone.toughness moBf == 5 &&
    (gCastDone.colors moBf).black &&
    gCastDone.hasSubtype moBf .orc && gCastDone.hasSubtype moBf .warrior &&
    inGraveyard gCastDone ⟨0⟩ "Swamp" && inHand gCastDone ⟨0⟩ "Plains"
  -- Branch C: If Mardu Outrider is countered, the discarded card stays in graveyard (paid on cast).
  let gCtr0 := withBlueMana (addToHand gCast0 testCounterEb2 ⟨1⟩) ⟨1⟩ 2
  let moC := handCardNamed gCtr0 ⟨0⟩ "Mardu Outrider"
  let swC := handCardNamed gCtr0 ⟨0⟩ "Swamp"
  let gCtrP := mustApply (mustApply gCtr0 ⟨0⟩ (.cast moC.id)) ⟨0⟩ .pay
  let gCtrOnStack := match gCtrP.pending with
    | .resolutionChoice p _ => mustApply gCtrP p (.discard swC.id)
    | _ => gCtrP
  let gCtrP1 := mustApply gCtrOnStack ⟨0⟩ .pass
  let moStackId := gCtrP1.stack.back!.objectId
  let ctrSpell := handCardNamed gCtrP1 ⟨1⟩ "Counter EB2 Test"
  let gCtrDone := Idle.settle
    (mustApply (mustApply (mustApply gCtrP1 ⟨1⟩ (.cast ctrSpell.id)) ⟨1⟩ (.target (.card moStackId))) ⟨1⟩ .pay) 50
  let counteredStillDiscarded := !onBattlefield gCtrDone "Mardu Outrider" &&
    inGraveyard gCtrDone ⟨0⟩ "Mardu Outrider" &&
    inGraveyard gCtrDone ⟨0⟩ "Swamp" &&
    inHand gCtrDone ⟨0⟩ "Plains"
  blockedWhenAlone && castOk && counteredStillDiscarded

/-! ### `Goblin Gang Leader` -/

#guard
  -- Branch A: Casting Goblin Gang Leader enters as a 2/2 red Goblin Warrior and creates
  -- two 1/1 red Goblin creature tokens when its ETB trigger resolves.
  let g0 := withRedMana (addToHand eb2Main goblinGangLeader ⟨0⟩) ⟨0⟩ 4
  let ggl := handCardNamed g0 ⟨0⟩ "Goblin Gang Leader"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ggl.id)) ⟨0⟩ .pay) 50
  let leader := namedPermanent gDone "Goblin Gang Leader"
  let goblinTokens := (gDone.permanentsOf ⟨0⟩).filter fun o =>
    o.printed.isToken && gDone.isCreature o && gDone.hasSubtype o .goblin &&
      (gDone.colors o).red && gDone.power o == 1 && gDone.toughness o == 1
  let etbOk := onBattlefield gDone "Goblin Gang Leader" &&
    gDone.power leader == 2 && gDone.toughness leader == 2 &&
    (gDone.colors leader).red &&
    gDone.hasSubtype leader .goblin && gDone.hasSubtype leader .warrior &&
    goblinTokens.size == 2
  -- Branch B (CR 113.7a): Destroying Goblin Gang Leader while its ETB trigger is on the stack
  -- still creates both 1/1 red Goblin creature tokens.
  let gK0 := withBlackMana (addToHand g0 testMurderEb2 ⟨1⟩) ⟨1⟩ 1
  let gglK := handCardNamed gK0 ⟨0⟩ "Goblin Gang Leader"
  let gKOnStack := passBoth (mustApply (mustApply gK0 ⟨0⟩ (.cast gglK.id)) ⟨0⟩ .pay)
  let etbQueued := gKOnStack.stack.size == 1 && onBattlefield gKOnStack "Goblin Gang Leader"
  let gKP1 := mustApply gKOnStack ⟨0⟩ .pass
  let leaderK := namedPermanent gKP1 "Goblin Gang Leader"
  let murder := handCardNamed gKP1 ⟨1⟩ "Murder EB2 Test"
  let gKDone := Idle.settle
    (mustApply (mustApply (mustApply gKP1 ⟨1⟩ (.cast murder.id)) ⟨1⟩ (.target (.permanent leaderK.id))) ⟨1⟩ .pay) 50
  let goblinTokensK := (gKDone.permanentsOf ⟨0⟩).filter fun o =>
    o.printed.isToken && gKDone.isCreature o && gKDone.hasSubtype o .goblin &&
      (gKDone.colors o).red && gKDone.power o == 1 && gKDone.toughness o == 1
  let lkiEtbOk := etbQueued && !onBattlefield gKDone "Goblin Gang Leader" && goblinTokensK.size == 2
  etbOk && lkiEtbOk

/-! ### `Velukan Dragon` -/

#guard
  -- Branch A: Attack trigger asks for d6 (`.chooseIndex 6`).
  -- Supplying index 0 (roll 1 -> X = 0): stays 5/5 and deals 5 unblocked combat damage.
  -- Supplying index 5 (roll 6 -> X = 5): becomes 10/5, deals 10 combat damage, and resets to 5/5 next turn!
  -- Also verifies Flying evasion (Grizzly Bears cannot block Velukan Dragon, Giant Spider with Reach can).
  let gBase := readyBfEb2 (addPermanent (addPermanent (addPermanent eb2Main velukanDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) giantSpider ⟨1⟩ ⟨1⟩)
  let vdId := (namedPermanent gBase "Velukan Dragon").id
  let bearsId := (namedPermanent gBase "Grizzly Bears").id
  let spiderId := (namedPermanent gBase "Giant Spider").id
  let gDeclAtk := skipToPending gBase .declareAttackers 40
  let gAtkTrig := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[vdId])
  let gRollPrompt := passBothRawEb2 gAtkTrig
  let askedD6 := gRollPrompt.pending == .resolveRandom (.chooseIndex 6)
  -- Roll 1 (index 0): +0/+0 -> 5/5, deals 5 unblocked damage
  let gRoll1 := Idle.settle (mustApply gRollPrompt ⟨0⟩ (.supplyIndex 0)) 40
  let vd1 := namedPermanent gRoll1 "Velukan Dragon"
  let roll1PowerOk := gRoll1.power vd1 == 5 && gRoll1.toughness vd1 == 5
  let gBlk1 := skipToPending gRoll1 .declareBlockers 40
  let bearsCantBlock := isErrEb2 (gBlk1.apply ⟨1⟩ (.declareBlockers #[(bearsId, vdId)]))
  let spiderCanBlock := (gBlk1.apply ⟨1⟩ (.declareBlockers #[(spiderId, vdId)])).isOk
  let gAfter1 := skipTo (mustApply gBlk1 ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let roll1DmgOk := (gAfter1.player ⟨1⟩).life == 15
  -- Roll 6 (index 5): +5/+0 -> 10/5, deals 10 unblocked damage, then expires at cleanup (5/5 next turn)
  let gRoll6 := Idle.settle (mustApply gRollPrompt ⟨0⟩ (.supplyIndex 5)) 40
  let vd6 := namedPermanent gRoll6 "Velukan Dragon"
  let roll6PowerOk := gRoll6.power vd6 == 10 && gRoll6.toughness vd6 == 5
  let gAfter6 := skipTo (mustApply (skipToPending gRoll6 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let roll6DmgOk := (gAfter6.player ⟨1⟩).life == 10 &&
    gAfter6.power (namedPermanent gAfter6 "Velukan Dragon") == 10
  let gNextTurn := skipTo (skipTo gAfter6 .end 40) .precombatMain 80
  let cleanupResetOk := gNextTurn.power (namedPermanent gNextTurn "Velukan Dragon") == 5 &&
    gNextTurn.toughness (namedPermanent gNextTurn "Velukan Dragon") == 5
  askedD6 && roll1PowerOk && bearsCantBlock && spiderCanBlock && roll1DmgOk &&
    roll6PowerOk && roll6DmgOk && cleanupResetOk

#guard
  -- Branch B: Blocking trigger on opponent's turn rolls d6 and pumps before combat damage!
  -- P1 attacks with 4/8 Flying Sky Golem; P0 blocks with Velukan Dragon and rolls 4 (index 3 -> +3/+0 = 8/5),
  -- dealing 8 combat damage to kill the 4/8 Sky Golem while surviving with 4 damage marked!
  let g0 := readyBfEb2 (addPermanent (addPermanent eb2Main velukanDragon ⟨0⟩ ⟨0⟩) testBigFlyerEb2 ⟨1⟩ ⟨1⟩)
  let gP1Turn := skipTo (skipTo g0 .end 40) .precombatMain 80
  let golemId := (namedPermanent gP1Turn "Sky Golem EB2 Test").id
  let vdId := (namedPermanent gP1Turn "Velukan Dragon").id
  let gP1Blk := skipToPending (mustApply (skipToPending gP1Turn .declareAttackers 40) ⟨1⟩ (.declareAttackers #[golemId])) .declareBlockers 40
  let gBlkTrig := mustApply gP1Blk ⟨0⟩ (.declareBlockers #[(vdId, golemId)])
  let gRollPrompt := passBothRawEb2 gBlkTrig
  let askedD6OnBlock := gRollPrompt.pending == .resolveRandom (.chooseIndex 6)
  let gRoll4 := Idle.settle (mustApply gRollPrompt ⟨0⟩ (.supplyIndex 3)) 40
  let vd4 := namedPermanent gRoll4 "Velukan Dragon"
  let blockBoostOk := gRoll4.power vd4 == 8 && gRoll4.toughness vd4 == 5
  let gAfterCombat := skipTo gRoll4 .postcombatMain 60
  let killedGolemAndSurvived := !onBattlefield gAfterCombat "Sky Golem EB2 Test" &&
    onBattlefield gAfterCombat "Velukan Dragon" &&
    (namedPermanent gAfterCombat "Velukan Dragon").status.damage == 4
  -- Branch C (CR 113.7a / 609.3): If Velukan Dragon is destroyed while its attack trigger is on the stack,
  -- the trigger still rolls the d6 cleanly without panicking.
  let gMid0 := addToHand (readyBfEb2 (addPermanent eb2Main velukanDragon ⟨0⟩ ⟨0⟩)) testMurderEb2 ⟨1⟩
  let vdMidId := (namedPermanent gMid0 "Velukan Dragon").id
  let gMidTrig := mustApply (skipToPending gMid0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[vdMidId])
  let gMidP1 := withBlackMana (mustApply gMidTrig ⟨0⟩ .pass) ⟨1⟩ 1
  let murderMid := handCardNamed gMidP1 ⟨1⟩ "Murder EB2 Test"
  let gMidKill := passBoth
    (mustApply (mustApply (mustApply gMidP1 ⟨1⟩ (.cast murderMid.id)) ⟨1⟩ (.target (.permanent vdMidId))) ⟨1⟩ .pay)
  let gMidPrompt := passBothRawEb2 gMidKill
  let midStillRolls := !onBattlefield gMidPrompt "Velukan Dragon" &&
    gMidPrompt.pending == .resolveRandom (.chooseIndex 6)
  let gMidDone := Idle.settle (mustApply gMidPrompt ⟨0⟩ (.supplyIndex 2)) 40
  let midResolvedCleanly := gMidDone.pending == .none && gMidDone.stack.isEmpty &&
    gMidDone.log.any (·.contains "rolls a 6-sided die and gets 3")
  askedD6OnBlock && blockBoostOk && killedGolemAndSurvived && midStillRolls && midResolvedCleanly

#guard
  -- `Game.replayEvents` determinism across Velukan Dragon's d6 attack roll and combat damage,
  -- plus `Agent.choose` cleanly casting an EB2 card (`Goblin Gang Leader`).
  let g0 := readyBfEb2 (addPermanent eb2Main velukanDragon ⟨0⟩ ⟨0⟩)
  let vdId := (namedPermanent g0 "Velukan Dragon").id
  let gTrig := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[vdId])
  let gRoll := passBothRawEb2 gTrig
  let gAfterRoll := Idle.settle (mustApply gRoll ⟨0⟩ (.supplyIndex 4)) 40
  let gAfter := skipTo (mustApply (skipToPending gAfterRoll .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let replayed := g0.replayEvents (gAfter.events.extract g0.events.size gAfter.events.size)
  let replayOk :=
    (replayed.player ⟨1⟩).life == (gAfter.player ⟨1⟩).life &&
      replayed.power (namedPermanent replayed "Velukan Dragon") == 9 &&
      (replayed.player ⟨1⟩).life == 11 &&
      replayed.events.size == gAfter.events.size &&
      replayed.activeEffects == gAfter.activeEffects
  let gAgent := withRedMana (addToHand eb2Main goblinGangLeader ⟨0⟩) ⟨0⟩ 4
  let agentOk :=
    match Agent.choose gAgent ⟨0⟩ with
    | some act => (gAgent.apply ⟨0⟩ act).isOk
    | none => false
  replayOk && agentOk

end Mtg.Engine.Tests
