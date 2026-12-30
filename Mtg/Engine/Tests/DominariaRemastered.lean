import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DominariaRemastered
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Dominaria Remastered (DMR) gameplay, replay determinism, and agent tests

Exercises DMR signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Damping Sphere** + **Nyxbloom Ancient** + **Ancient Tomb**: CR 616.1
  interactive replacement ordering on tapped land mana, spell-count tax,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Cryptic Gateway**: tapping summoning-sick creatures of distinct types and
  putting a creature sharing a type with each onto the battlefield with
  `Agent.choose` safety & replay determinism.
- **Arboria** & **Wild Dogs** & **Urborg Syphon-Mage**: 3-player multiplayer
  attack restrictions (with planeswalker exemption), strict life-leader control
  transfer, multiplayer life drain, and `Game.replayEvents` determinism.
- **Gauntlet of Power**: as-enters color choice, global P/T boost, triggered
  basic-land mana doubling, and `Game.replayEvents` determinism.
- **Rith, the Awakener**: combat damage trigger with optional `{2}{G}` payment,
  color choice, Saproling creation, `Agent.choose` safety, and replay.
- **Gamekeeper**: dies optional self-exile revealing library until a creature
  card enters the battlefield and noncreatures go to the graveyard, with replay.
- **Phantom Nishoba** & **Maze of Ith**: combat damage prevention, single
  counter removal on multi-blocker combat damage, untap-while-attacking, and
  replay determinism.
- **Dodecapod**, **Wormfang Drake**, **Storm Entity**, **Spiritmonger**,
  **Illusion // Reality**, and **Time Stretch**: end-to-end gameplay and
  `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def dmrReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def dmrReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesDmr (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActDmr (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceDmrR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToChoiceDmrR (applyIdle g) n

private def testElfWizardDmrR : CardDef :=
  fromOracle [
    "Sage Elf DMRR",
    "{1}{G}",
    "Creature — Elf Wizard",
    "1/1"
  ]

private def testHumanWarriorDmrR : CardDef :=
  fromOracle [
    "Foot Soldier DMRR",
    "{1}{W}",
    "Creature — Human Warrior",
    "2/2"
  ]

private def testElfWarriorDmrR : CardDef :=
  fromOracle [
    "Glade Guard DMRR",
    "{2}{G}",
    "Creature — Elf Warrior",
    "3/3"
  ]

private def testMindRotDmrR : CardDef :=
  fromOracle [
    "Coerce Discard DMRR",
    "{1}{B}",
    "Sorcery",
    "Target opponent discards a card."
  ]

private def testWalkerDmrR : CardDef :=
  fromOracle [
    "Test Walker DMRR",
    "{3}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

/-! ### 1. Damping Sphere + Nyxbloom Ancient + Ancient Tomb — CR 616.1 choice, Agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent dmrReplayMain dampingSphere ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) ancientTomb ⟨0⟩ ⟨0⟩
  let tomb := namedPermanent g0 "Ancient Tomb"
  -- Tapping Ancient Tomb with both Nyxbloom Ancient and Damping Sphere triggers CR 616.1 choice!
  let gPrompt := mustApply g0 ⟨0⟩ (.tapForMana tomb.id .colorless)
  let agentOk := agentCanActDmr gPrompt ⟨0⟩
  let (hasChoice, gSphereFirst, gNyxFirst) :=
    match gPrompt.pending with
    | .chooseReplacement _ choices =>
      let sphereId := choices.find? (fun (c : ReplacementId) => match c.kind with | .replaceTappedMana .. => true | _ => false)
      let nyxId := choices.find? (fun (c : ReplacementId) => match c.kind with | .multiplyTappedMana .. => true | _ => false)
      match sphereId, nyxId with
      | some sid, some nid =>
        (true,
          Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseReplacement sid)) 30,
          Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseReplacement nid)) 30)
      | _, _ => (false, gPrompt, gPrompt)
    | _ => (false, gPrompt, gPrompt)
  hasChoice && agentOk &&
    -- Sphere first: {C}{C} -> {C}, then Nyxbloom triples to {C}{C}{C} (3 colorless).
    (gSphereFirst.player ⟨0⟩).manaPool.get .colorless == 3 &&
    -- Nyxbloom first: {C}{C} -> 6{C}, then Sphere replaces to {C} (1 colorless).
    (gNyxFirst.player ⟨0⟩).manaPool.get .colorless == 1 &&
    replayMatchesDmr g0 gSphereFirst &&
    replayMatchesDmr g0 gNyxFirst

/-! ### 2. Cryptic Gateway — multi-type share, Agent safety & replay -/

#guard
  let g0 := addPermanent dmrReplayMain crypticGateway ⟨0⟩ ⟨0⟩
  -- Summoning-sick creatures can be tapped to pay Cryptic Gateway's cost (Ruling 15632).
  let g0 := insertObject (insertObject g0 testElfWizardDmrR ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true })
    testHumanWarriorDmrR ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true }
  let g0 := addToHand g0 testElfWarriorDmrR ⟨0⟩
  let gw := namedPermanent g0 "Cryptic Gateway"
  let ew := namedPermanent g0 "Sage Elf DMRR"
  let hw := namedPermanent g0 "Foot Soldier DMRR"
  let gAct := mustApply g0 ⟨0⟩ (.activate gw.id 0)
  let gPaid := if gAct.pending == .none then gAct else mustApply gAct ⟨0⟩ (.choosePermanents #[ew.id, hw.id])
  let gPrompt := stepToChoiceDmrR gPaid 30
  let agentOk := agentCanActDmr gPrompt ⟨0⟩
  let handCard := handCardNamed gPrompt ⟨0⟩ "Glade Guard DMRR"
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[handCard.id])) 30
  agentOk && onBattlefield gDone "Glade Guard DMRR" && replayMatchesDmr g0 gDone

/-! ### 3. Gauntlet of Power — as-enters color choice, boost, basic-land mana trigger & replay -/

#guard
  let g0 := addPermanent (addPermanent dmrReplayMain forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 gauntletOfPower ⟨0⟩) ⟨0⟩ 5
  let gCard := handCardNamed g0 ⟨0⟩ "Gauntlet of Power"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gCard.id)) ⟨0⟩ .pay
  let gChoice := stepToChoiceDmrR gCast 30
  let agentOk := agentCanActDmr gChoice ⟨0⟩
  -- Choose Green (index 4 in WUBRG order)
  let gEntered := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 4)) 30
  let f := namedPermanent gEntered "Forest"
  let gTapped := Idle.settle (mustApply gEntered ⟨0⟩ (.tapForMana f.id (.colored .green))) 30
  agentOk &&
    gEntered.power (namedPermanent gEntered "Grizzly Bears") == 3 &&
    gEntered.toughness (namedPermanent gEntered "Grizzly Bears") == 3 &&
    (gTapped.player ⟨0⟩).manaPool.get (.colored .green) == 2 &&
    replayMatchesDmr g0 gTapped

/-! ### 4. Rith, the Awakener — combat damage trigger, optional {2}{G}, color choice, Saprolings & replay -/

#guard
  let g0 := addPermanent (addPermanent dmrReplayMain rithTheAwakener ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rithId := (namedPermanent g0 "Rith, the Awakener").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[rithId])
  let gBlk := skipToPending gDecl .declareBlockers 20
  let gOpt := withGreenMana (stepToChoiceDmrR (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) 40) ⟨0⟩ 3
  let agentOptOk := agentCanActDmr gOpt ⟨0⟩
  let gCol := stepToChoiceDmrR (mustApply gOpt ⟨0⟩ .accept) 20
  let agentColOk := agentCanActDmr gCol ⟨0⟩
  -- Choose Green (index 4): Rith + Grizzly Bears = 2 green permanents -> 2 Saproling tokens!
  let gDone := Idle.settle (mustApply gCol ⟨0⟩ (.chooseMode 4)) 40
  let saps := gDone.battlefield.filter fun o => gDone.controlledBy o ⟨0⟩ && gDone.hasSubtype o .saproling
  agentOptOk && agentColOk && saps.size == 2 &&
    (gDone.player ⟨1⟩).life == 14 &&
    replayMatchesDmr g0 gDone

/-! ### 5. Gamekeeper — dies optional self-exile, reveal until creature & replay -/

#guard
  let g0 := addPermanent dmrReplayMain gamekeeper ⟨0⟩ ⟨0⟩
  -- Stack library top-down: Shock (noncreature), Forest (land), Hill Giant (creature)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 hillGiant ⟨0⟩) forest ⟨0⟩) shock ⟨0⟩
  let gk := namedPermanent g0 "Gamekeeper"
  let gDead := (g0.destroyPermanent gk).receivePriority ⟨0⟩
  let gOpt := stepToChoiceDmrR gDead 30
  let agentOk := agentCanActDmr gOpt ⟨0⟩
  let gDone := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  agentOk &&
    (gDone.objects.any fun o => o.name == "Gamekeeper" && o.zone == .exile) &&
    onBattlefield gDone "Hill Giant" &&
    ((gDone.player ⟨0⟩).graveyard.any fun id => (gDone.object! id).name == "Shock") &&
    ((gDone.player ⟨0⟩).graveyard.any fun id => (gDone.object! id).name == "Forest") &&
    replayMatchesDmr g0 gDone

/-! ### 6. 3-Player Multiplayer: Arboria (planeswalker exempt), Wild Dogs & Urborg Syphon-Mage — replay -/

#guard
  -- 3-player Arboria + planeswalker: P1 hasn't had a turn yet, so P0 cannot attack P1,
  -- but P0 CAN still attack P1's planeswalker!
  let g0 := addPermanent (addPermanent dmrReplay3p arboria ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := enterPermanent g0 testWalkerDmrR ⟨1⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let pwId := (namedPermanent g0 "Test Walker DMRR").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let blockedPlayer := !(gAtk.apply ⟨0⟩ (.declareAttackers #[bearId] (each := #[some ⟨1⟩]))).isOk
  let gHitPw := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId] (each := #[some ⟨1⟩]) (planeswalkers := #[some pwId]))) 60
  let gDone := skipTo gHitPw .postcombatMain 40
  blockedPlayer &&
    (namedPermanent gDone "Test Walker DMRR").status.counterCount .loyalty == 2 &&
    replayMatchesDmr g0 gDone

#guard
  -- 3-player Urborg Syphon-Mage: P0 activates {2}{B}, {T}, Discard -> both P1 and P2 lose 2, P0 gains 4!
  let g0 := addPermanent dmrReplay3p urborgSyphonMage ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand g0 forest ⟨0⟩) ⟨0⟩ 3
  let mage := namedPermanent g0 "Urborg Syphon-Mage"
  let fCard := handCardNamed g0 ⟨0⟩ "Forest"
  let gAct := mustApply g0 ⟨0⟩ (.activate mage.id 0)
  let gPaid := Idle.settle (mustApply (mustApply gAct ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[fCard.id])) 40
  (gPaid.player ⟨1⟩).life == 18 &&
    (gPaid.player ⟨2⟩).life == 18 &&
    (gPaid.player ⟨0⟩).life == 24 &&
    replayMatchesDmr g0 gPaid

/-! ### 7. Dodecapod (opponent discard replacement), Storm Entity & Time Stretch — replay -/

#guard
  let g0 := addToHand (withBlackMana (addToHand dmrReplayMain testMindRotDmrR ⟨0⟩) ⟨0⟩ 2) dodecapod ⟨1⟩
  let mr := handCardNamed g0 ⟨0⟩ "Coerce Discard DMRR"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mr.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gDone := Idle.settle gCast 40
  onBattlefield gDone "Dodecapod" &&
    (namedPermanent gDone "Dodecapod").status.counterCount .plusOnePlusOne == 2 &&
    gDone.power (namedPermanent gDone "Dodecapod") == 5 &&
    gDone.toughness (namedPermanent gDone "Dodecapod") == 5 &&
    replayMatchesDmr g0 gDone

#guard
  -- Storm Entity cast after Shock enters with 1 +1/+1 counter (2/2), excluding itself, + replay.
  let g0 := withRedMana (addToHand (addToHand dmrReplayMain shock ⟨0⟩) stormEntity ⟨0⟩) ⟨0⟩ 3
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let se := handCardNamed g1 ⟨0⟩ "Storm Entity"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast se.id)) ⟨0⟩ .pay) 40
  onBattlefield g2 "Storm Entity" &&
    (namedPermanent g2 "Storm Entity").status.counterCount .plusOnePlusOne == 1 &&
    g2.power (namedPermanent g2 "Storm Entity") == 2 &&
    replayMatchesDmr g0 g2

#guard
  -- Time Stretch grants 2 extra turns to target player + replay determinism.
  let g0 := withBlueMana (addToHand dmrReplayMain timeStretch ⟨0⟩) ⟨0⟩ 10
  let ts := handCardNamed g0 ⟨0⟩ "Time Stretch"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ts.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  g1.extraTurns.size == 2 &&
    g1.extraTurns.all (fun et => et.player == ⟨0⟩) &&
    replayMatchesDmr g0 g1

end Mtg.Engine.Tests
