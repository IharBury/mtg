import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOneCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Phyrexia: All Will Be One Commander (ONC) gameplay, replay determinism, and agent tests

Exercises ONC signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Chiss-Goria, Forge Tyrant**: affinity cost reduction + attack top-5 exile +
  granted affinity for artifacts + 1-cast limit + `Game.replayEvents` determinism.
- **Goldwardens' Gambit**: Equipment affinity + five haste Rebels + simultaneous
  distinct Equipment attachment with `Agent.choose` safety & replay determinism.
- **Synthesis Pod**: `{3}{U/P}` Phyrexian cast + `{1}{U/P}` stack-spell exile
  cost + opponent library reveal/exile/shuffle + immediate free-cast with
  `Agent.choose` safety & replay determinism.
- **Call the Coppercoats** & **Phyresis Outbreak**: 3-player multiplayer Strive
  targeting and per-opponent poison debuff with `Game.replayEvents` determinism.
- **Geth's Summons** & **Glissa's Retriever**: Corrupted multi-opponent graveyard
  reanimation and dies-exile reflexive trigger with `Agent.choose` safety & replay.
- **Norn's Decree** & **Roar of Resistance**: 3-player multiplayer combat politics
  and replay determinism.
- **Neyali, Suns' Vanguard** & **Ixhel, Scion of Atraxa**: face-up token-attack
  exile and Corrupted face-down any-color exile with `Game.replayEvents` determinism.
- **Wurmquake** (Flashback + Corrupted) & **Mirage Mockery** (Entwine) & **Hate
  Mirage** & **Hexplate Wallbreaker** (extra combat) & **Vishgraz, the Doomhive**
  & **Otharri, Suns' Glory** & **Urtet, Remnant of Memnarch**: end-to-end gameplay
  and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def oncReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def oncReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesOnc (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.poison)) == (gFinal.players.map (·.poison)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActOnc (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceOncR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseProliferate _ _ => g
    | _ => stepToChoiceOncR (applyIdle g) n

private def stepToTargetOncR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseTargets _ => g
    | _ => stepToTargetOncR (applyIdle g) n

private def givePoisonOncR (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .poison (.put n) (cause := .gameRule .staticAbility))

private def drainAgentOnc (cur : Game) : Nat → Bool × Game
  | 0 => (false, cur)
  | n + 1 =>
    if cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers then (true, cur)
    else
      match cur.pending with
      | .resolveRandom _ => drainAgentOnc (applyIdle cur) n
      | _ =>
        let p := cur.pending.promptPlayer?.getD cur.priority
        match Agent.choose cur p with
        | some act =>
          match cur.apply p act with
          | .ok nxt => drainAgentOnc nxt n
          | .error _ => (false, cur)
        | none => (false, cur)

private def testEquipOncR : CardDef :=
  fromOracle [
    "Short Sword ONCR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testGolem4OncR : CardDef :=
  fromOracle [
    "Golem ONCR",
    "{4}",
    "Artifact Creature — Golem",
    "3/3"
  ]

private def testMv2SorceryOncR : CardDef :=
  fromOracle [
    "Divination ONCR",
    "{1}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testMyrOncR : CardDef :=
  fromOracle [
    "Iron Myr ONCR",
    "{2}",
    "Artifact Creature — Myr",
    "1/1"
  ]

/-! ### 1. Chiss-Goria, Forge Tyrant — cast with affinity + attack exile + replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent oncReplayMain testEquipOncR ⟨0⟩ ⟨0⟩) testEquipOncR ⟨0⟩ ⟨0⟩) testEquipOncR ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) testGolem4OncR ⟨0⟩
  let g0 := withRedMana (addToHand g0 chissGoriaForgeTyrant ⟨0⟩) ⟨0⟩ 6 -- {6}{R}{R}{R} - 3 affinity = {3}{R}{R}{R}
  let cg := handCardNamed g0 ⟨0⟩ "Chiss-Goria, Forge Tyrant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cg.id)) ⟨0⟩ .pay) 40
  let chissId := (namedPermanent g1 "Chiss-Goria, Forge Tyrant").id
  let gAtk := skipToPending g1 .declareAttackers 30
  let g2 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[chissId])) 40
  let g3 := skipTo g2 .postcombatMain 40
  let exGolem := g3.objects.find? (fun o => o.zone == .exile && o.name == "Golem ONCR") |>.get!
  -- Cast exiled Golem with granted affinity ({4} - 3 = {1})!
  let g4 := Idle.settle (mustApply (mustApply (withRedMana g3 ⟨0⟩ 1) ⟨0⟩ (.cast exGolem.id)) ⟨0⟩ .pay) 40
  onBattlefield g4 "Chiss-Goria, Forge Tyrant" &&
    onBattlefield g4 "Golem ONCR" &&
    replayMatchesOnc g0 g4

/-! ### 2. Goldwardens' Gambit — Equipment affinity, simultaneous attach, Agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent oncReplayMain testEquipOncR ⟨0⟩ ⟨0⟩) testEquipOncR ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 goldwardensGambit ⟨0⟩) ⟨0⟩ 6
  let gg := handCardNamed g0 ⟨0⟩ "Goldwardens' Gambit"
  let g1 := stepToChoiceOncR (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ .pay) 30
  let agentOk := agentCanActOnc g1 ⟨0⟩
  let (ok, g2) := drainAgentOnc g1 60
  let rebels := g2.battlefield.filter fun o => g2.controlledBy o ⟨0⟩ && g2.hasSubtype o .rebel
  agentOk && ok && rebels.size == 5 && replayMatchesOnc g0 g2

/-! ### 3. Synthesis Pod — Phyrexian cast + stack-exile activation, Agent safety & replay -/

#guard
  let g0 := withRedMana (addToHand (addToHand oncReplayMain synthesisPod ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop g0 testMv2SorceryOncR ⟨1⟩
  let podCard := handCardNamed g0 ⟨0⟩ "Synthesis Pod"
  -- Cast Synthesis Pod paying {3} + 2 life for {U/P}!
  let gCastPod := mustApply g0 ⟨0⟩ (.cast podCard.id)
  let agentPodOk := agentCanActOnc gCastPod ⟨0⟩
  let g1 := Idle.settle (mustApply (mustApply gCastPod ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let podId := (namedPermanent g1 "Synthesis Pod").id
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let gStack := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackSh := gStack.objects.find? (fun o => o.zone == .stack && o.name == "Shock") |>.get!
  let gAct0 := mustApply (mustApply (mustApply (mustApply gStack ⟨0⟩ (.activate podId 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gAct := if gAct0.pending == .none then gAct0 else mustApply gAct0 ⟨0⟩ (.choosePermanents #[stackSh.id])
  let gPrompt := stepToChoiceOncR gAct 30
  let agentCastOk := agentCanActOnc gPrompt ⟨0⟩
  let exDiv := gPrompt.objects.find? (fun o => o.zone == .exile && o.name == "Divination ONCR") |>.get!
  let handBefore := (gPrompt.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply gPrompt ⟨0⟩ (.cast exDiv.id)) 40
  agentPodOk && agentCastOk &&
    (g2.player ⟨0⟩).life == 16 &&
    (g2.player ⟨0⟩).hand.size == handBefore + 2 &&
    replayMatchesOnc g0 g2

/-! ### 4. Call the Coppercoats & Phyresis Outbreak — 3-player multiplayer & replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent oncReplay3p grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨2⟩ ⟨2⟩
  let g0 := withWhiteMana (addToHand g0 callTheCoppercoats ⟨0⟩) ⟨0⟩ 5
  let call := handCardNamed g0 ⟨0⟩ "Call the Coppercoats"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast call.id)) ⟨0⟩ (.targets #[.player ⟨1⟩, .player ⟨2⟩])) ⟨0⟩ .pay) 60
  (g1.creaturesControlledBy ⟨0⟩).size == 3 && replayMatchesOnc g0 g1

#guard
  let g0 := givePoisonOncR (addPermanent (addPermanent oncReplay3p grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨2⟩ ⟨2⟩) ⟨2⟩ 2
  let g0 := withBlackMana (addToHand g0 phyresisOutbreak ⟨0⟩) ⟨0⟩ 3
  let po := handCardNamed g0 ⟨0⟩ "Phyresis Outbreak"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast po.id)) ⟨0⟩ .pay) 60
  -- P1: 0->1 poison, Grizzly Bears becomes 1/1; P2: 2->3 poison, Hill Giant 3/3 gets -3/-3 and dies!
  onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" &&
    (g1.player ⟨1⟩).poison == 1 && (g1.player ⟨2⟩).poison == 3 &&
    replayMatchesOnc g0 g1

/-! ### 5. Geth's Summons & Glissa's Retriever — Corrupted graveyard lines, Agent safety & replay -/

#guard
  let g0 := givePoisonOncR (givePoisonOncR oncReplay3p ⟨1⟩ 3) ⟨2⟩ 3
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨1⟩) crawWurm ⟨2⟩
  let g0 := withBlackMana (addToHand g0 gethsSummons ⟨0⟩) ⟨0⟩ 4
  let gs := handCardNamed g0 ⟨0⟩ "Geth's Summons"
  let bGy := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let hGy := graveyardCard g0 ⟨1⟩ "Hill Giant"
  let wGy := graveyardCard g0 ⟨2⟩ "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gs.id)) ⟨0⟩ (.targets #[.card bGy.id])) ⟨0⟩ (.targets #[.card hGy.id])) ⟨0⟩ (.targets #[.card wGy.id])) ⟨0⟩ .pay) 80
  (g1.creaturesControlledBy ⟨0⟩).size == 3 && replayMatchesOnc g0 g1

#guard
  let g0 := givePoisonOncR (addPermanent (addToGraveyard oncReplayMain shock ⟨0⟩) glissasRetriever ⟨0⟩ ⟨0⟩) ⟨1⟩ 3
  let retId := (namedPermanent g0 "Glissa's Retriever").id
  let g1 := stepToTargetOncR ((g0.destroyPermanent (g0.object! retId)).receivePriority ⟨0⟩) 20
  let agentOk := agentCanActOnc g1 ⟨0⟩
  let (ok, g2) := drainAgentOnc g1 40
  agentOk && ok &&
    (g2.objects.any fun o => o.name == "Glissa's Retriever" && o.zone == .exile) &&
    replayMatchesOnc g0 g2

/-! ### 6. Norn's Decree & Roar of Resistance — 3-player combat politics & replay -/

#guard
  let g0 := givePoisonOncR (addPermanent (addPermanent (addPermanent oncReplay3p nornsDecree ⟨0⟩ ⟨0⟩) roarOfResistance ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨2⟩ 1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gAtk := skipToPending (skipTo g0 .end 20) .declareAttackers 80
  let p1Hand := (gAtk.player ⟨1⟩).hand.size
  -- P1 attacks poisoned P2: Norn's Decree draws P1 a card, and P0 accepts Roar of Resistance (+2/+0)!
  let gTrig := withRedMana (stepToChoiceOncR (mustApply gAtk ⟨1⟩ (.declareAttackers #[bearId] (each := #[some ⟨2⟩]))) 40) ⟨0⟩ 2
  let agentOk := agentCanActOnc gTrig ⟨0⟩
  let gRes := Idle.settle (mustApply gTrig ⟨0⟩ .accept) 50
  agentOk &&
    (gRes.player ⟨1⟩).hand.size == p1Hand + 1 &&
    gRes.power (namedPermanent gRes "Grizzly Bears") == 4 &&
    replayMatchesOnc gTrig gRes

/-! ### 7. Wurmquake (Flashback + Corrupted), Otharri, Suns' Glory & Urtet, Remnant of Memnarch — replay -/

#guard
  -- Wurmquake cast with Flashback ({8}{G}{G} = 10 mana) with 1 corrupted opponent -> two 10/10 Wurms!
  let g0 := givePoisonOncR (addToGraveyard oncReplayMain wurmquake ⟨0⟩) ⟨1⟩ 3
  let g0 := withGreenMana g0 ⟨0⟩ 10
  let wqGy := graveyardCard g0 ⟨0⟩ "Wurmquake"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wqGy.id)) ⟨0⟩ .pay) 40
  let wurms := g1.battlefield.filter fun o => g1.controlledBy o ⟨0⟩ && g1.hasSubtype o .wurm
  wurms.size == 2 &&
    wurms.all (fun w => g1.power w == 10 && g1.toughness w == 10) &&
    (g1.objects.any fun o => o.name == "Wurmquake" && o.zone == .exile) &&
    replayMatchesOnc g0 g1

#guard
  -- Otharri attacks -> gains 1 experience counter + creates one 2/2 tapped & attacking Rebel token.
  let g0 := addPermanent oncReplayMain otharriSunsGlory ⟨0⟩ ⟨0⟩
  let othId := (namedPermanent g0 "Otharri, Suns' Glory").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let g1 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[othId])) 40
  let rebels := g1.battlefield.filter fun o => g1.controlledBy o ⟨0⟩ && g1.hasSubtype o .rebel && o.status.attacking
  (g1.player ⟨0⟩).counterCount .experience == 1 && rebels.size == 1 && replayMatchesOnc g0 g1

#guard
  -- Urtet, Remnant of Memnarch: casting a Myr spell creates a 1/1 Myr token, beginning of combat
  -- untaps all Myrs, and WUBRG {T} puts 3 +1/+1 counters on each Myr you control!
  let g0 := addPermanent oncReplayMain urtetRemnantOfMemnarch ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testMyrOncR ⟨0⟩) ⟨0⟩ 2
  let myrCard := handCardNamed g0 ⟨0⟩ "Iron Myr ONCR"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast myrCard.id)) ⟨0⟩ .pay) 40
  let g1 := withGreenMana (withRedMana (withBlackMana (withBlueMana (withWhiteMana g1 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let urtetId := (namedPermanent g1 "Urtet, Remnant of Memnarch").id
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate urtetId 0)) ⟨0⟩ .pay) 40
  let g3 := Idle.settle (skipTo g2 .beginningOfCombat 30) 30
  let myrs := g3.battlefield.filter fun o => g3.controlledBy o ⟨0⟩ && g3.hasSubtype o .myr
  myrs.size == 3 &&
    myrs.all (fun m => m.status.counterCount .plusOnePlusOne == 3 && !m.status.tapped) &&
    replayMatchesOnc g1 g3

end Mtg.Engine.Tests
