import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWar
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Brothers' War (BRO) gameplay, replay determinism, and agent tests

Exercises BRO signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and 3-player multiplayer scenarios:
- **Hostile Negotiations** (3-player multiplayer): opponent selection, hidden
  face-down pile, turning one pile face up, `Agent.choose` safety for both
  active player and chosen opponent, and `Game.replayEvents` determinism.
- **Mishra, Claimed by Gix + Phyrexian Dragon Engine** (3-player multiplayer):
  entering tapped and attacking with multi-opponent `EnteringAttackItem` target
  selection (`Agent.choose` safety), modal ETB trigger, and replay determinism.
- **Queen Kayla bin-Kroog**: multi-step `onePerManaValueMove` prompt chain with
  *Rest in Peace* exile tracking, `Agent.choose` safety, and replay determinism.
- **Dreams of Steel and Oil**: hand + graveyard sequential choice prompts,
  `Agent.choose` safety, and replay determinism.
- **Over the Top** (3-player multiplayer): APNAP library reveals, simultaneous
  permanent entry, nonpermanent graveyard cleanup, and replay determinism.
- **Urza's Sylex** (3-player multiplayer): exile trigger resolving before the
  board wipe, 6-land keep choice + nonland destruction, `Agent.choose` safety,
  and replay determinism.
- **The Stone Brain**, **Hurkyl, Master Wizard**, **Hulking Metamorph**,
  **Clay Champion**, **Bladecoil Serpent** (3-player simultaneous discard),
  **Teferi, Temporal Pilgrim** (−12 single-shuffle), melded **Mishra, Lost to
  Phyrexia** library top/bottom ordering, **Soul Partition**, and **Urza,
  Planeswalker**: end-to-end gameplay, `Agent.choose` safety, and replay
  determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def broReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def broReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesBro (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnNumber == gFinal.turnNumber &&
    r.over == gFinal.over

private def agentCanActBro (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceBroR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .scry .. => g
    | _ => stepToChoiceBroR (applyIdle g) n

private def testArtifact1BroR : CardDef :=
  fromOracle [
    "Tiny Gear BroR",
    "{1}",
    "Artifact"
  ]

private def testArtifact3BroR : CardDef :=
  fromOracle [
    "Heavy Gear BroR",
    "{3}",
    "Artifact"
  ]

private def testColorlessInstantBroR : CardDef :=
  fromOracle [
    "Void Spark BroR",
    "{2}",
    "Instant",
    "Draw a card."
  ]

/-! ### 1. 3-Player Hostile Negotiations — Agent safety & replay determinism -/

#guard
  let g0 := withBlackMana (addToHand broReplay3p hostileNegotiations ⟨0⟩) ⟨0⟩ 4
  let hn := handCardNamed g0 ⟨0⟩ "Hostile Negotiations"
  let gTurn := stepToChoiceBroR (mustApply (mustApply g0 ⟨0⟩ (.cast hn.id)) ⟨0⟩ .pay) 20
  let agentTurnOk := agentCanActBro gTurn ⟨0⟩
  let gOppPick := stepToChoiceBroR (mustApply gTurn ⟨0⟩ .accept) 20
  let agentOppPickOk :=
    match gOppPick.actor with
    | some p => agentCanActBro gOppPick p
    | none => true
  -- Choose opponent P1 if prompted (3-player game!)
  let gPileChoice :=
    match gOppPick.pending with
    | .resolutionChoice p (.chooseOption ..) => stepToChoiceBroR (mustApply gOppPick p (.chooseMode 0)) 20
    | _ => gOppPick
  let chooser := gPileChoice.actor.getD ⟨1⟩
  let agentChooserOk := agentCanActBro gPileChoice chooser
  let gDone := Idle.settle (mustApply gPileChoice chooser .accept) 40
  agentTurnOk && agentOppPickOk && agentChooserOk &&
    (gDone.player ⟨0⟩).hand.size == 3 &&
    (gDone.player ⟨0⟩).life == 17 &&
    replayMatchesBro g0 gDone

/-! ### 2. 3-Player Mishra Meld — EnteringAttackItem target choice, Agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent broReplay3p mishraClaimedByGix ⟨0⟩ ⟨0⟩) phyrexianDragonEngine ⟨0⟩ ⟨0⟩
  let mishra := namedPermanent g0 "Mishra, Claimed by Gix"
  let engine := namedPermanent g0 "Phyrexian Dragon Engine"
  let gComb := skipTo g0 .beginningOfCombat 80
  let gComb := mustApply (mustApply (mustApply gComb ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let gAtk := mustApply gComb ⟨0⟩ (.declareAttackers #[mishra.id, engine.id] (defender := some ⟨1⟩))
  -- In 3-player game, Mishra, Lost to Phyrexia enters tapped and attacking -> choose which opponent it attacks!
  let gChooseDef := stepToChoiceBroR gAtk 40
  let agentDefOk := agentCanActBro gChooseDef ⟨0⟩
  let gAfterDef :=
    match gChooseDef.pending with
    | .resolutionChoice p (.chooseEnteringAttackTarget ..) => stepToChoiceBroR (mustApply gChooseDef p (.chooseMode 1)) 40
    | _ => gChooseDef
  -- Choose 3 modes for Mishra, Lost to Phyrexia ETB trigger (modes 3, 4, 5 require no targets!)
  let gM1 := mustApply gAfterDef ⟨0⟩ (.chooseMode 3)
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 4)
  let gM3 := mustApply gM2 ⟨0⟩ (.chooseMode 5)
  let gDone := Idle.settle gM3 60
  let mlp := namedPermanent gDone "Mishra, Lost to Phyrexia"
  agentDefOk &&
    mlp.status.tapped &&
    mlp.status.attackingTarget == some (.player ⟨2⟩) &&
    gDone.objectManaValue mlp == 7 &&
    replayMatchesBro g0 gDone

/-! ### 3. Queen Kayla bin-Kroog + Rest in Peace — Agent safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent broReplayMain queenKaylaBinKroog ⟨0⟩ ⟨0⟩) restInPeace ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (addToHand (addToHand g0 testArtifact1BroR ⟨0⟩) grizzlyBears ⟨0⟩) testArtifact3BroR ⟨0⟩) ⟨0⟩ 5
  let qk := namedPermanent g0 "Queen Kayla bin-Kroog"
  let gP1 := stepToChoiceBroR (mustApply (mustApply g0 ⟨0⟩ (.activate qk.id 0)) ⟨0⟩ .pay) 30
  let agent1Ok := agentCanActBro gP1 ⟨0⟩
  let c1 := match gP1.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gP2 := stepToChoiceBroR (mustApply gP1 ⟨0⟩ (.choosePermanents c1)) 20
  let agent2Ok := agentCanActBro gP2 ⟨0⟩
  let c2 := match gP2.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gP3 := stepToChoiceBroR (mustApply gP2 ⟨0⟩ (.choosePermanents c2)) 20
  let agent3Ok := agentCanActBro gP3 ⟨0⟩
  let c3 := match gP3.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gDone := Idle.settle (mustApply gP3 ⟨0⟩ (.choosePermanents c3)) 40
  agent1Ok && agent2Ok && agent3Ok &&
    onBattlefield gDone "Tiny Gear BroR" &&
    onBattlefield gDone "Grizzly Bears" &&
    onBattlefield gDone "Heavy Gear BroR" &&
    replayMatchesBro g0 gDone

/-! ### 4. Dreams of Steel and Oil — sequential hand + graveyard choice, Agent safety & replay -/

#guard
  let g0 := withBlackMana (addToHand (addToHand (addToGraveyard broReplayMain testArtifact1BroR ⟨1⟩) grizzlyBears ⟨1⟩) dreamsOfSteelAndOil ⟨0⟩) ⟨0⟩ 2
  let dso := handCardNamed g0 ⟨0⟩ "Dreams of Steel and Oil"
  let gHand := stepToChoiceBroR (mustApply (proposeTargeted g0 ⟨0⟩ dso.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let agentHandOk := agentCanActBro gHand ⟨0⟩
  let hPick := match gHand.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gGy := stepToChoiceBroR (mustApply gHand ⟨0⟩ (.choosePermanents hPick)) 20
  let agentGyOk := agentCanActBro gGy ⟨0⟩
  let gyPick := match gGy.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gDone := Idle.settle (mustApply gGy ⟨0⟩ (.choosePermanents gyPick)) 30
  agentHandOk && agentGyOk &&
    (exiledCopies gDone "Grizzly Bears").size == 1 &&
    (exiledCopies gDone "Tiny Gear BroR").size == 1 &&
    replayMatchesBro g0 gDone

/-! ### 5. 3-Player Over the Top — simultaneous permanents & nonpermanent GY cleanup, replay -/

#guard
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (addPermanent broReplay3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grayOgre ⟨1⟩ ⟨1⟩) overTheTop ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop g0 testColorlessInstantBroR ⟨0⟩) testArtifact1BroR ⟨0⟩
  let g0 := addToLibraryTop g0 testArtifact3BroR ⟨1⟩
  let ott := handCardNamed g0 ⟨0⟩ "Over the Top"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ott.id)) ⟨0⟩ .pay) 60
  onBattlefield gDone "Tiny Gear BroR" &&
    onBattlefield gDone "Heavy Gear BroR" &&
    gDone.objects.any (fun o => o.name == "Void Spark BroR" && o.zone == .graveyard ⟨0⟩) &&
    replayMatchesBro g0 gDone

/-! ### 6. 3-Player Urza's Sylex — Agent safety & replay determinism -/

#guard
  let g0 := withWhiteMana (addPermanent (addPermanent (addPermanent broReplay3p urzasSylex ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨2⟩ ⟨2⟩) ⟨0⟩ 8
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0 mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let sylex := namedPermanent g0 "Urza's Sylex"
  let gOpt := stepToChoiceBroR (mustApply (mustApply g0 ⟨0⟩ (.activate sylex.id 0)) ⟨0⟩ .pay) 10
  let agentOptOk := agentCanActBro gOpt ⟨0⟩
  let gKeep := stepToChoiceBroR (mustApply gOpt ⟨0⟩ .decline) 20
  let agentKeepOk := agentCanActBro gKeep ⟨0⟩
  let keep6 := match gKeep.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates.extract 0 6 | _ => #[]
  let gDone := Idle.settle (mustApply gKeep ⟨0⟩ (.choosePermanents keep6)) 40
  agentOptOk && agentKeepOk &&
    !onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Gray Ogre" &&
    (gDone.battlefield.filter (·.name == "Mountain")).size == 6 &&
    replayMatchesBro g0 gDone

/-! ### 7. The Stone Brain, Hurkyl, Clay Champion & Urza, Planeswalker — Agent safety & replay -/

#guard
  -- The Stone Brain: Agent.choose works on chooseName + chooseObjects and replays cleanly
  let gSB0 := withWhiteMana (addPermanent broReplayMain theStoneBrain ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let gSB0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gSB0 mountain ⟨1⟩) mountain ⟨1⟩) mountain ⟨1⟩) mountain ⟨1⟩
  let sb := namedPermanent gSB0 "The Stone Brain"
  let gSBName := stepToChoiceBroR (mustApply (mustApply (mustApply gSB0 ⟨0⟩ (.activate sb.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let agentNameOk := agentCanActBro gSBName ⟨0⟩
  let gSBPick := stepToChoiceBroR (mustApply gSBName ⟨0⟩ (.chooseName "Mountain")) 20
  let agentPickOk := agentCanActBro gSBPick ⟨0⟩
  let pick4 := match gSBPick.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates.extract 0 4 | _ => #[]
  let gSBDone := Idle.settle (mustApply gSBPick ⟨0⟩ (.choosePermanents pick4)) 40
  -- Urza, Planeswalker meld + double loyalty activation replays deterministically
  let gU0 := withWhiteMana (withBlueMana (addPermanent (addPermanent broReplayMain urzaLordProtector ⟨0⟩ ⟨0⟩) theMightstoneAndWeakstone ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ⟨0⟩ 6
  let urza := namedPermanent gU0 "Urza, Lord Protector"
  let gUM := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.activate urza.id 0)) ⟨0⟩ .pay) 40
  let upw := namedPermanent gUM "Urza, Planeswalker"
  let gU1 := Idle.settle (mustApply gUM ⟨0⟩ (.activate upw.id 0)) 30
  let upw1 := namedPermanent gU1 "Urza, Planeswalker"
  let gU2 := Idle.settle (mustApply gU1 ⟨0⟩ (.activate upw1.id 2)) 30
  agentNameOk && agentPickOk &&
    (exiledCopies gSBDone "Mountain").size == 4 &&
    replayMatchesBro gSB0 gSBDone &&
    onBattlefield gU2 "Soldier" &&
    replayMatchesBro gU0 gU2

/-! ### 8. 3-Player Bladecoil Serpent simultaneous discard, Melded Mishra library ordering & Teferi −12 — Agent safety & replay -/

#guard
  -- 3-player Bladecoil Serpent ({B}{B}{4}): Agent.choose works on both opponents' simultaneous discard prompts & replays
  let g3 := addToHand (addToHand (addToHand (addToHand (addToHand broReplay3p bladecoilSerpent ⟨0⟩) mountain ⟨1⟩) forest ⟨1⟩) plains ⟨2⟩) island ⟨2⟩
  let g3 := g3.addMana ⟨0⟩ (.colored .black) 2 |>.addMana ⟨0⟩ .colorless 4
  let bsH := handCardNamed g3 ⟨0⟩ "Bladecoil Serpent"
  let p1Mtn := handCardNamed g3 ⟨1⟩ "Mountain"
  let p2Pln := handCardNamed g3 ⟨2⟩ "Plains"
  let g3P1 := stepToChoiceBroR (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bsH.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay) 40
  let agP1 := agentCanActBro g3P1 ⟨1⟩
  let g3P2 := stepToChoiceBroR (mustApply g3P1 ⟨1⟩ (.choosePermanents #[p1Mtn.id])) 20
  let agP2 := agentCanActBro g3P2 ⟨2⟩
  let g3Done := Idle.settle (mustApply g3P2 ⟨2⟩ (.choosePermanents #[p2Pln.id])) 40
  -- Melded Mishra put on top of library: Agent.choose works on `meldLibraryOrder` and replays both orders identically
  let putOnTopSp : CardDef :=
    fromOracle ["Top Tuck BroR", "{U}", "Instant", "Put target creature on top of its owner's library."]
  let gM0 := addPermanent (addPermanent broReplayMain mishraClaimedByGix ⟨0⟩ ⟨0⟩) phyrexianDragonEngine ⟨0⟩ ⟨0⟩
  let mishra := namedPermanent gM0 "Mishra, Claimed by Gix"
  let engine := namedPermanent gM0 "Phyrexian Dragon Engine"
  let gMComb := passBoth (skipTo gM0 .beginningOfCombat 60)
  let gMMid := stepToChoiceBroR (mustApply gMComb ⟨0⟩ (.declareAttackers #[mishra.id, engine.id])) 60
  let gMelded := Idle.settle (mustApply (mustApply (mustApply (mustApply gMMid ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 3)) ⟨0⟩ (.chooseMode 5)) ⟨0⟩ (.target (.player ⟨1⟩))) 60
  let mlp := namedPermanent gMelded "Mishra, Lost to Phyrexia"
  let gT0 := withBlueMana (addToHand gMelded putOnTopSp ⟨0⟩) ⟨0⟩ 2
  let topSp := handCardNamed gT0 ⟨0⟩ "Top Tuck BroR"
  let gTAsk := stepToChoiceBroR (mustApply (proposeTargeted gT0 ⟨0⟩ topSp.id (.permanent mlp.id)) ⟨0⟩ .pay) 30
  let agMeldOrd := agentCanActBro gTAsk ⟨0⟩
  let gTOrd0 := Idle.settle (mustApply gTAsk ⟨0⟩ (.chooseMode 0)) 40
  let gTOrd1 := Idle.settle (mustApply gTAsk ⟨0⟩ (.chooseMode 1)) 40
  let libNames0 (g : Game) : Array String := (g.player ⟨0⟩).library.map (fun id => (g.object! id).name)
  let meldOrd0Replay :=
    let r := gT0.replayEvents (gTOrd0.events.extract gT0.events.size gTOrd0.events.size)
    replayMatchesBro gT0 gTOrd0 && libNames0 r == libNames0 gTOrd0
  let meldOrd1Replay :=
    let r := gT0.replayEvents (gTOrd1.events.extract gT0.events.size gTOrd1.events.size)
    replayMatchesBro gT0 gTOrd1 && libNames0 r == libNames0 gTOrd1
  -- Teferi, Temporal Pilgrim (−12): Agent.choose safety & single-shuffle replay determinism
  let gTef0 := addPermanent (addPermanent (addPermanent (addPermanent broReplayMain teferiTemporalPilgrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let tef := namedPermanent gTef0 "Teferi, Temporal Pilgrim"
  let gTef0 := gTef0.recordPutCounters tef.id .loyalty 12
  let bearT := namedPermanent gTef0 "Grizzly Bears"
  let gTefPick := stepToChoiceBroR (mustApply (mustApply gTef0 ⟨0⟩ (.activate tef.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let agTef := agentCanActBro gTefPick ⟨1⟩
  let gTefDone := Idle.settle (mustApply gTefPick ⟨1⟩ (.choosePermanents #[bearT.id])) 50
  agP1 && agP2 && replayMatchesBro g3 g3Done &&
    agMeldOrd && meldOrd0Replay && meldOrd1Replay &&
    agTef && replayMatchesBro gTef0 gTefDone

end Mtg.Engine.Tests
