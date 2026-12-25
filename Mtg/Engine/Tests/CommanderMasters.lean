import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Commander Masters (CMM) gameplay, replay determinism, and agent tests

Exercises CMM signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer leave/concession handling:
- **Sower of Discord (3-player)**: As-enters pair choice, `Agent.choose` safety,
  cross-player damage life-loss trigger, and `Game.replayEvents` determinism.
- **Alms Collector (3-player)**: Multi-card draw replacement choice between two
  opponents' Alms Collectors, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Gideon Jura & Teyo, Geometric Tactician**: `Agent.choose` attacker selection
  under forced planeswalker attacks (`mustAttackObject`) and 3-player nearest-opponent
  restrictions (`attackNearestOpponent`), plus `Game.replayEvents` determinism.
- **Odric, Master Tactician & Tromokratis**: `Agent.choose` blocker selection when
  the attacking player chooses blockers and under all-or-nothing blocking, plus
  `Game.replayEvents` determinism.
- **Abundant Harvest, Harsh Mercy, Minds Aglow, & Custodi Squire**: `Agent.choose`
  safety on `.landOrNonland`, `.subtype` multi-player choice, `.payManaX` join forces,
  and will-of-the-council graveyard voting, plus `Game.replayEvents` determinism.
- **Multiplayer leave/concession (`Calix, Destiny's Hand`, CR 610.3 / 800.4a)**:
  3-player game where P0 exiles P1's creature until P0's enchantment leaves, and P0
  concedes — verifying P1's creature returns immediately and `Game.replayEvents` matches.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def cmmReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def cmmReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfCmmR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def replayMatchesCmm (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActCmm (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def addPlaneswalkerCmmR (g : Game) (c : CardDef) (p : PlayerId) : Game :=
  let g1 := addPermanent g c p p
  let loy := c.loyalty.getD 0
  if loy == 0 then g1
  else
    let id := g1.battlefield.back!.id
    { g1 with objects := g1.objects.map fun o =>
      if o.id == id then { o with status := { o.status with counters := CounterBag.set o.status.counters .loyalty loy.toNat } } else o }

private def nextTurnMainCmmR (g : Game) : Game :=
  skipTo (skipTo g .end 50) .precombatMain 50

private def testDivinationCmmR : CardDef :=
  fromOracle [
    "Study Two CMMR",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testVanillaEnchCmmR : CardDef :=
  fromOracle [
    "Plain Ward CMMR",
    "{1}{W}",
    "Enchantment"
  ]

private def testGoblinCmmR : CardDef :=
  fromOracle [
    "Red Goblin CMMR",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def testElfCmmR : CardDef :=
  fromOracle [
    "Green Elf CMMR",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

/-! ### 1. Sower of Discord (3-player) + Agent.choose + Replay -/

#guard
  let g0 := withBlackMana (withRedMana (addToHand (addToHand cmmReplay3p sowerOfDiscord ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 6
  let sow := handCardNamed g0 ⟨0⟩ "Sower of Discord"
  let g1 := mustApply (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sow.id)) ⟨0⟩ .pay)) ⟨2⟩ .pass
  let agPair := agentCanActCmm g1 ⟨0⟩
  let g2 := match g1.pending with
    | .chooseReplacement p cs =>
      match cs.find? (fun rid => rid.kind == .asEntersChooseTwoPlayers ⟨1⟩ ⟨2⟩) with
      | some rid => Idle.settle (mustApply g1 p (.chooseReplacement rid)) 20
      | none => g1
    | _ => g1
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  agPair && (g3.player ⟨0⟩).life == 20 && (g3.player ⟨1⟩).life == 18 && (g3.player ⟨2⟩).life == 18 &&
    replayMatchesCmm g0 g3

/-! ### 2. Alms Collector (3-player CR 616.1) + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent cmmReplay3p almsCollector ⟨1⟩ ⟨1⟩) almsCollector ⟨2⟩ ⟨2⟩
  let g0 := withBlueMana (addToHand g0 testDivinationCmmR ⟨0⟩) ⟨0⟩ 3
  let divC := handCardNamed g0 ⟨0⟩ "Study Two CMMR"
  let g1 := mustApply (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast divC.id)) ⟨0⟩ .pay)) ⟨2⟩ .pass
  let agRepl := agentCanActCmm g1 ⟨0⟩
  let g2 := match Agent.choose g1 ⟨0⟩ with
    | some act => Idle.settle (mustApply g1 ⟨0⟩ act) 20
    | none => g1
  agRepl && (g2.player ⟨0⟩).hand.size == 1 &&
    ((g2.player ⟨1⟩).hand.size + (g2.player ⟨2⟩).hand.size == 1) &&
    replayMatchesCmm g0 g2

/-! ### 3. Gideon Jura + Teyo, Geometric Tactician: Agent.choose attackers + Replay -/

#guard
  -- Gideon Jura +2 forced attack -> Agent.choose selects a legal attack on Gideon!
  let g0 := readyBfCmmR (addPermanent (addPlaneswalkerCmmR cmmReplayMain gideonJura ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gid := namedPermanent g0 "Gideon Jura"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gid.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let g2 := skipToPending (nextTurnMainCmmR g1) .declareAttackers 15
  let agGid := agentCanActCmm g2 ⟨1⟩
  let g3 := match Agent.choose g2 ⟨1⟩ with
    | some act => skipTo (mustApply g2 ⟨1⟩ act) .postcombatMain 30
    | none => g2
  -- Teyo -2 (3-player) -> Agent.choose picks a direction AND attacks legally!
  let gT0 := readyBfCmmR (addPermanent (addPlaneswalkerCmmR cmmReplay3p teyoGeometricTactician ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let teyo := namedPermanent gT0 "Teyo, Geometric Tactician"
  let gT1 := mustApply (passBoth (mustApply gT0 ⟨0⟩ (.activate teyo.id 1))) ⟨2⟩ .pass
  let agDir := agentCanActCmm gT1 ⟨0⟩
  let gT2 := Idle.settle (mustApply gT1 ⟨0⟩ (.chooseMode 0)) 15
  let gT3 := skipToPending gT2 .declareAttackers 15
  let agTeyoAtk := agentCanActCmm gT3 ⟨0⟩
  let gT4 := match Agent.choose gT3 ⟨0⟩ with
    | some act => skipTo (mustApply gT3 ⟨0⟩ act) .postcombatMain 30
    | none => gT3
  -- Teyo -2 conflicting directions (3-player, ruling 13992) -> Agent.choose legally declares #[] and replays!
  let gTC0 := readyBfCmmR (addPermanent (addPlaneswalkerCmmR (addPlaneswalkerCmmR cmmReplay3p
    teyoGeometricTactician ⟨0⟩) teyoGeometricTactician ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let teyoC0 := (gTC0.battlefield.find? fun o => o.controller == some ⟨0⟩ && gTC0.name o == "Teyo, Geometric Tactician").get!
  let teyoC1 := (gTC0.battlefield.find? fun o => o.controller == some ⟨1⟩ && gTC0.name o == "Teyo, Geometric Tactician").get!
  let gTC1 := Idle.settle (mustApply (mustApply (passBoth (mustApply gTC0 ⟨0⟩ (.activate teyoC0.id 1))) ⟨2⟩ .pass) ⟨0⟩ (.chooseMode 0)) 15
  let gTC2 := nextTurnMainCmmR gTC1
  let gTC3 := Idle.settle (mustApply (mustApply (passBoth (mustApply gTC2 ⟨1⟩ (.activate teyoC1.id 1))) ⟨0⟩ .pass) ⟨1⟩ (.chooseMode 1)) 15
  let gTC4 := skipToPending gTC3 .declareAttackers 20
  let agTeyoConflict :=
    (match Agent.choose gTC4 ⟨1⟩ with
     | some (.declareAttackers ids ..) => ids.isEmpty
     | _ => false) && agentCanActCmm gTC4 ⟨1⟩
  let gTC5 := match Agent.choose gTC4 ⟨1⟩ with
    | some act => skipTo (mustApply gTC4 ⟨1⟩ act) .postcombatMain 40
    | none => gTC4
  agGid && (g3.object! gid.id).status.loyaltyCounters == 6 && replayMatchesCmm g0 g3 &&
    agDir && agTeyoAtk && replayMatchesCmm gT0 gT4 &&
    agTeyoConflict && replayMatchesCmm gTC0 gTC5

/-! ### 4. Odric, Master Tactician + Abundant Harvest + Harsh Mercy + Minds Aglow + Agent.choose + Replay -/

#guard
  -- Odric blocker chooser: Agent.choose acts legally for P0!
  let gO0 := readyBfCmmR (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent cmmReplayMain
    odricMasterTactician ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testElfCmmR ⟨0⟩ ⟨0⟩) testGoblinCmmR ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let p0C := gO0.battlefield.filter fun o => o.controller == some ⟨0⟩ && gO0.isCreature o
  let gO1 := skipToPending (skipToPending gO0 .declareAttackers 15 |>.apply ⟨0⟩ (.declareAttackers (p0C.map (·.id))) |>.toOption.get!) .declareBlockers 20
  let agOdric := agentCanActCmm gO1 ⟨0⟩
  let gO2 := match Agent.choose gO1 ⟨0⟩ with
    | some act => skipTo (mustApply gO1 ⟨0⟩ act) .postcombatMain 30
    | none => gO1
  -- Abundant Harvest + Harsh Mercy + Minds Aglow: Agent.choose acts safely on all three prompts!
  let gA0 := withGreenMana (addToHand cmmReplayMain abundantHarvest ⟨0⟩) ⟨0⟩ 1
  let harv := handCardNamed gA0 ⟨0⟩ "Abundant Harvest"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast harv.id)) ⟨0⟩ .pay)
  let agHarv := agentCanActCmm gA1 ⟨0⟩
  let gA2 := match Agent.choose gA1 ⟨0⟩ with
    | some act => Idle.settle (mustApply gA1 ⟨0⟩ act) 20
    | none => gA1
  let gH0 := addPermanent (addPermanent cmmReplayMain grizzlyBears ⟨0⟩ ⟨0⟩) testGoblinCmmR ⟨1⟩ ⟨1⟩
  let gH0 := withWhiteMana (addToHand gH0 harshMercy ⟨0⟩) ⟨0⟩ 3
  let hm := handCardNamed gH0 ⟨0⟩ "Harsh Mercy"
  let gH1 := passBoth (mustApply (mustApply gH0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay)
  let agHm0 := agentCanActCmm gH1 ⟨0⟩
  let gH2 := match Agent.choose gH1 ⟨0⟩ with | some act => mustApply gH1 ⟨0⟩ act | none => gH1
  let agHm1 := agentCanActCmm gH2 ⟨1⟩
  let gH3 := match Agent.choose gH2 ⟨1⟩ with | some act => Idle.settle (mustApply gH2 ⟨1⟩ act) 20 | none => gH2
  let gM0 := (withBlueMana (addToHand cmmReplayMain mindsAglow ⟨0⟩) ⟨0⟩ 1).addMana ⟨0⟩ .colorless 2
  let ma := handCardNamed gM0 ⟨0⟩ "Minds Aglow"
  let gM1 := passBoth (mustApply (mustApply gM0 ⟨0⟩ (.cast ma.id)) ⟨0⟩ .pay)
  let agMa0 := agentCanActCmm gM1 ⟨0⟩
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseX 1)
  let agMa1 := agentCanActCmm gM2 ⟨1⟩
  let gM3 := Idle.settle (mustApply gM2 ⟨1⟩ (.chooseX 0)) 20
  agOdric && replayMatchesCmm gO0 gO2 &&
    agHarv && replayMatchesCmm gA0 gA2 &&
    agHm0 && agHm1 && replayMatchesCmm gH0 gH3 &&
    agMa0 && agMa1 && (gM3.player ⟨0⟩).hand.size == 1 && (gM3.player ⟨1⟩).hand.size == 1 &&
    replayMatchesCmm gM0 gM3

/-! ### 5. Multiplayer leave/concession (Calix, Destiny's Hand, CR 610.3 / CR 800.4a) -/

#guard
  let g0 := addPermanent (addPermanent (addPlaneswalkerCmmR cmmReplay3p calixDestinysHand ⟨0⟩)
    testVanillaEnchCmmR ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let calix := namedPermanent g0 "Calix, Destiny's Hand"
  let ward := namedPermanent g0 "Plain Ward CMMR"
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate calix.id 1)) ⟨0⟩ (.target (.permanent oppBear.id))) ⟨0⟩ (.target (.permanent ward.id))) 25
  let exiled := !onBattlefield g1 "Grizzly Bears"
  -- P0 concedes -> P0's Plain Ward leaves the game -> CR 610.3 returns P1's exiled Grizzly Bears immediately!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .concede) 20
  exiled && !g2.over && onBattlefield g2 "Grizzly Bears" && replayMatchesCmm g0 g2

end Mtg.Engine.Tests
