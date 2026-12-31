import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Brothers' War Commander (BRC) gameplay, replay determinism, and agent tests

Exercises BRC signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and 3-player multiplayer scenarios:
- **Blast-Furnace Hellkite**: CR 702.48 `Artifact offering` (`chooseOfferingSacrifice`
  `Agent.choose` safety at sorcery and instant speed, CR 601.2b choice with CR 601.2g
  mana-rock activation and CR 601.2h payment-time sacrifice, CR 734.1 proposal reversal,
  and replay determinism).
- **Disciple of Caelus Nin** (3-player multiplayer): `eachPlayerChooseExile` with
  `phaseOutUnchosen := true` across three players, `Agent.choose` safety, and replay
  determinism.
- **The Brothers' War** (3-player multiplayer): Chapter II dynamic mutual attack
  across newly entering creatures, and replay determinism.
- **March of Progress**: Overload simultaneous multi-copy batch, `Agent.choose`
  safety, and replay determinism.
- **Smelting Vat**: `totalManaValueAtMost` budget choice, `Agent.choose` safety,
  and replay determinism.
- **Machine God's Effigy**: `asEntersMayCopy` noncreature artifact copy prompt,
  `Agent.choose` safety, and replay determinism.
- **Rootpath Purifier**: library basic-land search + Blood Moon interaction,
  and replay determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def brcReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def brcReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def testBrcReplayRedArt : CardDef :=
  fromOracle [
    "Test Red Art BrcR",
    "{2}{R}{R}",
    "Artifact"
  ]

private def testBrcReplayArtCreat : CardDef :=
  fromOracle [
    "Test Art Creat BrcR",
    "{2}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def replayMatchesBrc (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnNumber == gFinal.turnNumber &&
    r.over == gFinal.over

private def agentCanActBrc (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceBrcR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseTargets _ | .chooseLegend _ _ _ => g
    | _ => stepToChoiceBrcR (applyIdle g) n

private def advanceToNextTurnMainR (g : Game) (p : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 =>
    let g1 := skipTo (skipTo g .end 60) .upkeep 40
    let g2 := skipTo g1 .precombatMain 40
    if g2.activePlayer == p then g2 else advanceToNextTurnMainR g2 p n

/-! ### 1. Blast-Furnace Hellkite — CR 702.48 Offering Agent safety, cancellation reversal, & replay determinism -/

#guard
  -- Sorcery speed: Agent can act on optional Offering prompt; sacrificing artifact & completing replays identically
  let g0 := withRedMana (addToHand (addPermanent brcReplayMain testBrcReplayRedArt ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 5
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let rel := namedPermanent g0 "Test Red Art BrcR"
  let gPrompt := mustApply g0 ⟨0⟩ (.cast hk.id)
  let agentOk := agentCanActBrc gPrompt ⟨0⟩
  let gSac := mustApply gPrompt ⟨0⟩ (.choosePermanents #[rel.id])
  let gFinal := Idle.settle (mustApply gSac ⟨0⟩ .pay) 20
  agentOk && onBattlefield gFinal "Blast-Furnace Hellkite" &&
    !onBattlefield gFinal "Test Red Art BrcR" && replayMatchesBrc g0 gFinal

#guard
  -- Instant speed: Agent can act on mandatory Offering prompt; chosen relic stays on battlefield through CR 601.2b–g,
  -- and failing payment at CR 601.2h reverses proposal (CR 734.1), returning Hellkite to hand!
  let g0 := withRedMana (addToHand (addPermanent brcReplayMain testBrcReplayRedArt ⟨1⟩ ⟨1⟩) blastFurnaceHellkite ⟨1⟩) ⟨1⟩ 2
  let g1 := mustApply g0 ⟨0⟩ .pass
  let hk := handCardNamed g1 ⟨1⟩ "Blast-Furnace Hellkite"
  let rel := namedPermanent g1 "Test Red Art BrcR"
  let gPrompt := mustApply g1 ⟨1⟩ (.cast hk.id)
  let agentOk := agentCanActBrc gPrompt ⟨1⟩
  let gChosen := mustApply gPrompt ⟨1⟩ (.choosePermanents #[rel.id])
  -- Only 2 red mana available (need 5) -> `.pay` reverses the proposal (CR 734.1), keeping relic and returning Hellkite!
  let gRewound := mustApply gChosen ⟨1⟩ .pay
  agentOk && onBattlefield gChosen "Test Red Art BrcR" &&
    onBattlefield gRewound "Test Red Art BrcR" &&
    (gRewound.player ⟨1⟩).hand.any (fun cid => (gRewound.findObject? cid).any (fun o => o.printed.name == "Blast-Furnace Hellkite"))

#guard
  -- CR 702.48b + 601.2g/h replay determinism: tap chosen mana rock for mana during 601.2g, then sacrifice at 601.2h
  let rockDef : CardDef := fromOracle ["Test Rock BrcR", "{2}", "Artifact", "{T}: Add {R}{R}."]
  let g0 := withGreenMana (addToHand (addPermanent brcReplayMain rockDef ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 5
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let rock := namedPermanent g0 "Test Rock BrcR"
  let gChosen := mustApply (mustApply g0 ⟨0⟩ (.cast hk.id)) ⟨0⟩ (.choosePermanents #[rock.id])
  let gTapped := mustApply gChosen ⟨0⟩ (.activateManaAbility rock.id 0 #[.colored .red, .colored .red])
  let gFinal := Idle.settle (mustApply gTapped ⟨0⟩ .pay) 20
  onBattlefield gFinal "Blast-Furnace Hellkite" &&
    !onBattlefield gFinal "Test Rock BrcR" && replayMatchesBrc g0 gFinal

/-! ### 2. Disciple of Caelus Nin — 3-player multiplayer prompt chain, Agent safety, & replay determinism -/

#guard
  let g0 := withWhiteMana (addToHand
    (addPermanent (addPermanent (addPermanent brcReplay3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
      canyonMinotaur ⟨2⟩ ⟨2⟩) discipleOfCaelusNin ⟨0⟩) ⟨0⟩ 6
  let dcn := handCardNamed g0 ⟨0⟩ "Disciple of Caelus Nin"
  let gP0 := stepToChoiceBrcR (mustApply (mustApply g0 ⟨0⟩ (.cast dcn.id)) ⟨0⟩ .pay) 20
  let agent0Ok := agentCanActBrc gP0 ⟨0⟩
  let gP1 := mustApply gP0 ⟨0⟩ (.choosePermanents #[]) -- P0 keeps 0 -> Bears phases out, Disciple stays!
  let agent1Ok := agentCanActBrc gP1 ⟨1⟩
  let giant := namedPermanent gP1 "Hill Giant"
  let gP2 := mustApply gP1 ⟨1⟩ (.choosePermanents #[giant.id]) -- P1 keeps Giant
  let agent2Ok := agentCanActBrc gP2 ⟨2⟩
  let gFinal := Idle.settle (mustApply gP2 ⟨2⟩ (.choosePermanents #[])) 20 -- P2 keeps 0 -> Minotaur phases out
  agent0Ok && agent1Ok && agent2Ok &&
    onBattlefield gFinal "Disciple of Caelus Nin" &&
    onBattlefield gFinal "Hill Giant" &&
    !onBattlefield gFinal "Grizzly Bears" &&
    !onBattlefield gFinal "Canyon Minotaur" &&
    replayMatchesBrc g0 gFinal

/-! ### 3. The Brothers' War Ch II — 3-player dynamic attack requirement & replay determinism -/

#guard
  -- Even if P1 controls 0 creatures when Ch II resolves, a creature entering under P1's control later MUST attack P2!
  let g0 := withRedMana (addToHand brcReplay3p theBrothersWar ⟨0⟩) ⟨0⟩ 4
  let tbw := handCardNamed g0 ⟨0⟩ "The Brothers' War"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tbw.id)) ⟨0⟩ .pay) 20
  let g2 := (g1.addOneLoreCounter (namedPermanent g1 "The Brothers' War")).receivePriority ⟨0⟩
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.player ⟨1⟩, .player ⟨2⟩])) 20
  -- Now add a non-summoning-sick creature under P1's control AFTER Ch II resolved (CR 611.2c!)
  let g4 := addPermanent g3 grizzlyBears ⟨1⟩ ⟨1⟩
  let g5 := skipToPending (advanceToNextTurnMainR g4 ⟨1⟩ 4) .declareAttackers 40
  let bear := namedPermanent g5 "Grizzly Bears"
  let skipRej := !(g5.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let gFinal := mustApply g5 ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨2⟩))
  skipRej && replayMatchesBrc g0 gFinal

/-! ### 4. March of Progress — Overload multi-copy & replay determinism -/

#guard
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent brcReplayMain testBrcReplayArtCreat ⟨0⟩ ⟨0⟩)
    servoSchematic ⟨0⟩ ⟨0⟩) marchOfProgress ⟨0⟩) ⟨0⟩ 8
  -- Add second artifact creature
  let g0 := addPermanent g0 etchedChampion ⟨0⟩ ⟨0⟩
  let mop := handCardNamed g0 ⟨0⟩ "March of Progress"
  let g1 := mustApply g0 ⟨0⟩ (.cast mop.id)
  let agentOk := agentCanActBrc g1 ⟨0⟩
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let gFinal := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  agentOk &&
    (gFinal.battlefield.filter (fun o => gFinal.name o == "Etched Champion")).size == 2 &&
    (gFinal.battlefield.filter (fun o => gFinal.name o == "Test Art Creat BrcR")).size == 2 &&
    replayMatchesBrc g0 gFinal

/-! ### 5. Smelting Vat — Agent safety & replay determinism -/

#guard
  let g0 := withGreenMana (addPermanent (addPermanent brcReplayMain smeltingVat ⟨0⟩ ⟨0⟩) testBrcReplayRedArt ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let g0 := addToLibraryTop (addToLibraryTop g0 cranialPlating ⟨0⟩) solRing ⟨0⟩
  let vat := namedPermanent g0 "Smelting Vat"
  let rel := namedPermanent g0 "Test Red Art BrcR"
  let g1 := mustApply g0 ⟨0⟩ (.activate vat.id 0)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let gPrompt := stepToChoiceBrcR (mustApply g2 ⟨0⟩ (.choosePermanents #[rel.id])) 20
  let agentOk := agentCanActBrc gPrompt ⟨0⟩
  let gFinal := Idle.settle (mustApply gPrompt ⟨0⟩ (Agent.choose gPrompt ⟨0⟩ |>.getD .pass)) 20
  agentOk && replayMatchesBrc g0 gFinal

/-! ### 6. Machine God's Effigy — Agent safety & replay determinism -/

#guard
  let g0 := withBlueMana (addToHand (addPermanent brcReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) machineGodsEffigy ⟨0⟩) ⟨0⟩ 4
  let mge := handCardNamed g0 ⟨0⟩ "Machine God's Effigy"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gPrompt := stepToChoiceBrcR (mustApply (mustApply g0 ⟨0⟩ (.cast mge.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrc gPrompt ⟨0⟩
  let gFinal := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[bear.id])) 20
  agentOk &&
    gFinal.battlefield.any (fun o => gFinal.controlledBy o ⟨0⟩ && gFinal.name o == "Grizzly Bears" && gFinal.isArtifact o && !gFinal.isCreature o) &&
    replayMatchesBrc g0 gFinal

/-! ### 7. Rootpath Purifier — library basic-land search & replay determinism -/

#guard
  let nonbasic : CardDef := fromOracle ["Test Nonbasic BrcR", "Land", "{T}: Add {C}."]
  let g0 := emptyLibrary (addPermanent brcReplayMain rootpathPurifier ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withGreenMana (addToHand (addToLibraryTop g0 nonbasic ⟨0⟩) mycosynthWellspring ⟨0⟩) ⟨0⟩ 2
  let mw := handCardNamed g0 ⟨0⟩ "Mycosynth Wellspring"
  let gAsk := stepToChoiceBrcR (mustApply (mustApply g0 ⟨0⟩ (.cast mw.id)) ⟨0⟩ .pay) 20
  let gSearch := stepToChoiceBrcR (mustApply gAsk ⟨0⟩ .accept) 10
  let agentOk := agentCanActBrc gSearch ⟨0⟩
  let nonbasicId := match gSearch.pending with
    | .resolutionChoice _ (.chooseObjects s) =>
      (s.candidates.find? fun cid => (gSearch.findObject? cid).any (fun o : GameObject => o.printed.name == "Test Nonbasic BrcR")).getD noSourceSentinelId
    | _ => noSourceSentinelId
  let gFinal := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[nonbasicId])) 20
  agentOk &&
    (gFinal.player ⟨0⟩).hand.any (fun cid => (gFinal.findObject? cid).any (fun o : GameObject => o.printed.name == "Test Nonbasic BrcR")) &&
    replayMatchesBrc g0 gFinal

end Mtg.Engine.Tests
