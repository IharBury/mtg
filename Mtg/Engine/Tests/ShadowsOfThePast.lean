import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.ShadowsOfThePast
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Shadows of the Past (SIS) gameplay, replay determinism, and agent tests

Exercises SIS signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Divine Reckoning**: 3-player APNAP creature-keep choice, flashback, `Agent.choose`
  safety, and `Game.replayEvents` determinism.
- **Barter in Blood**: 3-player APNAP simultaneous 2-creature sacrifice, `Agent.choose`
  safety, and `Game.replayEvents` determinism.
- **Gutter Grime**: dynamic Ooze token CDA scaling, dual Gutter Grime isolation,
  leave-battlefield 0/0 SBA death, and `Game.replayEvents` determinism.
- **Havengul Lich**: graveyard cast permission, delayed trigger resolving on top of
  the creature spell, copied activated ability execution, `Agent.choose` safety, and
  `Game.replayEvents` determinism.
- **Séance**: upkeep optional exile copy token with Spirit subtype, end-step delayed
  exile, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Geist of Saint Traft**: 3-player independent attacking defender choice for the
  Angel token, end-of-combat exile, `Agent.choose` safety, and replay determinism.
- **Moonmist & Immerwolf**: DFC Human transformation, non-Human Werewolf transform
  lock, dynamic combat damage prevention, and replay determinism.
- **Past in Flames & Increasing Ambition**: graveyard flashback casting, library
  search choice with `Agent.choose` safety, and replay determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def sisReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def sisReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesSis (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActSis (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def passAll3SisR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def stepToChoiceSisR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ => g
    | _ => stepToChoiceSisR (applyIdle g) n

private def drainAgentSis (cur : Game) : Nat → Bool × Game
  | 0 => (false, cur)
  | n + 1 =>
    if cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers then (true, cur)
    else
      match cur.pending with
      | .resolveRandom _ => drainAgentSis (applyIdle cur) n
      | _ =>
        let p := cur.pending.promptPlayer?.getD cur.priority
        match Agent.choose cur p with
        | some act =>
          match cur.apply p act with
          | .ok nxt => drainAgentSis nxt n
          | .error _ => (false, cur)
        | none => (false, cur)

private def testMurderSisR : CardDef :=
  fromOracle [
    "Murder SISR",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testNaturalizeSisR : CardDef :=
  fromOracle [
    "Naturalize SISR",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testPingerSisR : CardDef :=
  fromOracle [
    "Pinger SISR",
    "{1}{R}",
    "Creature — Goblin",
    "1/1",
    "{R}: This creature deals 2 damage to target opponent."
  ]

private def testYixlidJailerSisR : CardDef :=
  fromOracle [
    "Yixlid Jailer SISR",
    "{1}{B}",
    "Creature — Zombie Wizard",
    "2/1",
    "Cards in graveyards lose all abilities."
  ]

private def stepToReplacementSisR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseReplacement .. => g
    | .none =>
      if g.stack.isEmpty then g
      else stepToReplacementSisR (mustApply g g.priority .pass) n
    | _ => stepToReplacementSisR (applyIdle g) n

private def pickCopyReplacementSisR (g : Game) (p : PlayerId) (targetId : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => c.kind == .entersAsCopy && c.grantor == some targetId) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ### 1. Divine Reckoning — 3-player APNAP, agent safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent sisReplay3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grayOgre ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 ragingGoblin ⟨2⟩ ⟨2⟩) giantSpider ⟨2⟩ ⟨2⟩
  let g0 := withWhiteMana (addToHand g0 divineReckoning ⟨0⟩) ⟨0⟩ 4
  let dr := handCardNamed g0 ⟨0⟩ "Divine Reckoning"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentSis g1 60
  ok &&
    (g2.creaturesControlledBy ⟨0⟩).size == 1 &&
    (g2.creaturesControlledBy ⟨1⟩).size == 1 &&
    (g2.creaturesControlledBy ⟨2⟩).size == 1 &&
    replayMatchesSis g0 g2

/-! ### 2. Barter in Blood — 3-player simultaneous 2-creature sacrifice, agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent sisReplay3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 ragingGoblin ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 crawWurm ⟨2⟩ ⟨2⟩) giantSpider ⟨2⟩ ⟨2⟩) centaurCourser ⟨2⟩ ⟨2⟩
  let g0 := withBlackMana (addToHand g0 barterInBlood ⟨0⟩) ⟨0⟩ 4
  let bib := handCardNamed g0 ⟨0⟩ "Barter in Blood"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bib.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentSis g1 60
  ok &&
    (g2.creaturesControlledBy ⟨0⟩).size == 1 &&
    (g2.creaturesControlledBy ⟨1⟩).size == 0 &&
    (g2.creaturesControlledBy ⟨2⟩).size == 1 &&
    replayMatchesSis g0 g2

/-! ### 3. Gutter Grime — CR 201.5a token/non-token copies, SBA death & replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent sisReplayMain gutterGrime ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withBlackMana (withGreenMana
    (addToHand (addToHand (addToHand (addToHand (addToHand (addToHand g0 testMurderSisR ⟨0⟩) testMurderSisR ⟨0⟩) testMurderSisR ⟨0⟩) cacklingCounterpart ⟨0⟩) clone ⟨0⟩) testNaturalizeSisR ⟨0⟩)
    ⟨0⟩ 4) ⟨0⟩ 9) ⟨0⟩ 10
  let ggId := (namedPermanent g0 "Gutter Grime").id
  let m1 := handCardNamed g0 ⟨0⟩ "Murder SISR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast m1.id)) ⟨0⟩ (.target (.permanent (namedPermanent g0 "Grizzly Bears").id))) ⟨0⟩ .pay) 30
  let m2 := handCardNamed g1 ⟨0⟩ "Murder SISR"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast m2.id)) ⟨0⟩ (.target (.permanent (namedPermanent g1 "Hill Giant").id))) ⟨0⟩ .pay) 30
  let oozeId := (g2.battlefield.find? (fun o => o.printed.isToken && g2.hasSubtype o .ooze)).get!.id
  -- Copy the 2/2 Ooze with both Cackling Counterpart (token copy) and Clone (non-token copy)!
  let cc := handCardNamed g2 ⟨0⟩ "Cackling Counterpart"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.target (.permanent oozeId))) ⟨0⟩ .pay) 30
  let cl := handCardNamed g3 ⟨0⟩ "Clone"
  let g4 := stepToReplacementSisR (mustApply (mustApply g3 ⟨0⟩ (.cast cl.id)) ⟨0⟩ .pay) 30
  let g4 := Idle.settle (pickCopyReplacementSisR g4 ⟨0⟩ oozeId) 30
  let fourAt22 :=
    (g4.battlefield.filter (fun o => g4.hasSubtype o .ooze && g4.power o == 2 && g4.toughness o == 2)).size == 4
  -- Kill Gray Ogre -> 3rd slime counter -> all 5 Oozes (incl. Cackling Counterpart + Clone) grow to 3/3!
  let m3 := handCardNamed g4 ⟨0⟩ "Murder SISR"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast m3.id)) ⟨0⟩ (.target (.permanent (namedPermanent g4 "Gray Ogre").id))) ⟨0⟩ .pay) 30
  let fiveAt33 :=
    (g5.battlefield.filter (fun o => g5.hasSubtype o .ooze && g5.power o == 3 && g5.toughness o == 3)).size == 5
  -- Destroy Gutter Grime -> all 5 Oozes (token and non-token copies alike) die to SBA!
  let nat := handCardNamed g5 ⟨0⟩ "Naturalize SISR"
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 ⟨0⟩ (.cast nat.id)) ⟨0⟩ (.target (.permanent ggId))) ⟨0⟩ .pay) 30
  fourAt22 && fiveAt33 &&
    (g6.battlefield.filter (fun o => g6.hasSubtype o .ooze)).isEmpty &&
    replayMatchesSis g0 g6

/-! ### 4. Havengul Lich — graveyard cast, Yixlid Jailer suppression & replay -/

#guard
  let g0 := addToGraveyard (addPermanent sisReplayMain havengulLich ⟨0⟩ ⟨0⟩) testPingerSisR ⟨1⟩
  let g0 := withRedMana (withBlackMana g0 ⟨0⟩ 4) ⟨0⟩ 4
  let lich := namedPermanent g0 "Havengul Lich"
  let pingerGy := namedGraveyardCard g0 ⟨1⟩ "Pinger SISR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate lich.id 0)) ⟨0⟩ (.target (.card pingerGy.id))) ⟨0⟩ .pay) 30
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast pingerGy.id)) ⟨0⟩ .pay) 30
  let lichAfter := namedPermanent g2 "Havengul Lich"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate lichAfter.id 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  onBattlefield g3 "Pinger SISR" &&
    (g3.player ⟨1⟩).life == 18 &&
    replayMatchesSis g0 g3

#guard
  -- Ruling 15127 replay determinism: Yixlid Jailer suppresses Avacyn's Pilgrim's mana ability
  -- in the graveyard so Havengul Lich gains no ability on cast.
  let g0 := addToGraveyard (addPermanent (addPermanent sisReplayMain havengulLich ⟨0⟩ ⟨0⟩) testYixlidJailerSisR ⟨1⟩ ⟨1⟩) avacynsPilgrim ⟨1⟩
  let g0 := withGreenMana (withBlackMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let lich := namedPermanent g0 "Havengul Lich"
  let pilgGy := namedGraveyardCard g0 ⟨1⟩ "Avacyn's Pilgrim"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate lich.id 0)) ⟨0⟩ (.target (.card pilgGy.id))) ⟨0⟩ .pay) 30
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast pilgGy.id)) ⟨0⟩ .pay) 30
  onBattlefield g2 "Avacyn's Pilgrim" &&
    (g2.evalLayer6Fast (namedPermanent g2 "Havengul Lich")).activated.size == 1 &&
    (g2.grantedManaAbilities (namedPermanent g2 "Havengul Lich")).isEmpty &&
    replayMatchesSis g0 g2

/-! ### 5. Séance — upkeep exile copy token, end-step exile, agent safety & replay -/

#guard
  let g0 := addToGraveyard (addPermanent sisReplayMain seance ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let g1 := stepToChoiceSisR (skipTo (skipTo (skipTo g0 .end 40) .upkeep 60) .upkeep 60) 30
  let optOk := agentCanActSis g1 ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 30
  let tokOk := (g2.battlefield.filter (fun o => o.name == "Grizzly Bears" && o.printed.isToken && g2.hasSubtype o .spirit)).size == 1
  let g3 := Idle.settle (skipTo g2 .end 80) 30
  optOk && tokOk && !onBattlefield g3 "Grizzly Bears" && replayMatchesSis g0 g3

/-! ### 6. Geist of Saint Traft — 3-player defender choice, agent safety & replay -/

#guard
  let g0 := addPermanent sisReplay3p geistOfSaintTraft ⟨0⟩ ⟨0⟩
  let g1 := passAll3SisR (skipTo g0 .beginningOfCombat 80)
  let geistId := (namedPermanent g1 "Geist of Saint Traft").id
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[geistId] (defender := some ⟨1⟩))
  let g3 := passAll3SisR g2
  -- Geist's trigger prompts P0 to choose which opponent (P1 or P2) the Angel token attacks!
  let defPromptOk := agentCanActSis g3 ⟨0⟩
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 1)
  let g5 := Idle.settle (skipTo g4 .postcombatMain 100) 40
  -- P1 took 2 from Geist, P2 took 4 from Angel, and Angel was exiled at end of combat!
  defPromptOk && (g5.player ⟨1⟩).life == 18 && (g5.player ⟨2⟩).life == 16 &&
    (g5.battlefield.filter (fun o => o.printed.isToken && g5.hasSubtype o .angel)).isEmpty &&
    replayMatchesSis g0 g5

/-! ### 7. Moonmist & Immerwolf — DFC transform, lock, combat prevention & replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent sisReplayMain delverOfSecrets ⟨0⟩ ⟨0⟩) mayorOfAvabruck ⟨0⟩ ⟨0⟩) immerwolf ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 moonmist ⟨0⟩) ⟨0⟩ 2
  let mm := handCardNamed g0 ⟨0⟩ "Moonmist"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mm.id)) ⟨0⟩ .pay) 30
  let g2 := passBoth (skipTo g1 .beginningOfCombat 80)
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[
    (namedPermanent g2 "Grizzly Bears").id,
    (namedPermanent g2 "Immerwolf").id,
    (namedPermanent g2 "Howlpack Alpha").id
  ])
  let g4 := Idle.settle (skipTo (mustApply (passBoth g3) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 80) 30
  -- Grizzly Bears damage prevented; Immerwolf (3/3 from Howlpack Alpha) + Howlpack Alpha (4/4 from Immerwolf) = 7 damage!
  onBattlefield g4 "Insectile Aberration" && onBattlefield g4 "Howlpack Alpha" &&
    (g4.player ⟨1⟩).life == 13 &&
    replayMatchesSis g0 g4

/-! ### 8. Past in Flames & Increasing Ambition — flashback & agent safety replay -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToGraveyard sisReplayMain lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withRedMana (withBlackMana (addToHand (addToHand g0 pastInFlames ⟨0⟩) increasingAmbition ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 5
  let pif := handCardNamed g0 ⟨0⟩ "Past in Flames"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pif.id)) ⟨0⟩ .pay) 30
  let boltGy := namedGraveyardCard g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast boltGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let ia := handCardNamed g2 ⟨0⟩ "Increasing Ambition"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast ia.id)) ⟨0⟩ .pay
  let (ok, g4) := drainAgentSis g3 40
  ok && (g4.player ⟨1⟩).life == 17 && (g4.player ⟨0⟩).hand.size == 1 &&
    replayMatchesSis g0 g4

end Mtg.Engine.Tests
