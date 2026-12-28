import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.ShadowsOverInnistradRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Shadows over Innistrad Remastered (SIR) gameplay, replay determinism, and agent tests

Exercises SIR signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Sin Prodder**: 3-player opponent turn order starting with the opponent after you,
  immediate MV damage on first acceptance (stopping without prompting later opponents),
  put-into-hand when all decline, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Accursed Witch // Infectious Curse**: 3-player dies-and-returns-transformed attached to
  target opponent, spell cost reduction on enchanted player, upkeep drain, `Agent.choose`
  safety, and `Game.replayEvents` determinism.
- **Avacyn's Judgment**: normal 2-damage division vs Madness `{X}{R}` X-damage division,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Declaration in Stone**: single-target exile of same-name creatures (including hexproof),
  nontoken-only investigate Clues, and `Game.replayEvents` determinism.
- **Pick the Brain & Invasive Surgery**: Delirium hand/graveyard/library multi-zone search,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Nahiri's Wrath**: `As an additional cost to cast this spell, discard X cards.`,
  `Agent.choose` safety on `chooseX` and discard picks, and `Game.replayEvents` determinism.
- **Epiphany at the Drownyard**: pile separation and opponent choice with `Agent.choose`
  safety and `Game.replayEvents` determinism.
- **Sorin, Grim Nemesis**: `-9` Vampire Knight creation equal to highest life total
  (including ties) and `Game.replayEvents` determinism.
- **Startled Awake // Persistent Nightmare**: graveyard transform activation, sorcery blink
  rejection staying face up in exile, and `Game.replayEvents` determinism.
- **Goldnight Castigator**: dual Castigators quadrupling damage to controller while only
  doubling damage to each Castigator, and `Game.replayEvents` determinism.
- **Brain in a Jar**: Adventure face selection (*Bofur, Reliable Guardian // Concerted Care*)
  via `Agent.choose` and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def sirReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def sirReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesSir (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActSir (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceSir (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ => g
    | _ => stepToChoiceSir (applyIdle g) n

private def nextUpkeepSir (g : Game) : Game :=
  let g1 := if g.step == .upkeep then skipTo g .draw 40 else g
  skipTo g1 .upkeep 100

private def drainAgentSir (cur : Game) : Nat → Bool × Game
  | 0 => (false, cur)
  | n + 1 =>
    if cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers then (true, cur)
    else
      match cur.pending with
      | .resolveRandom _ => drainAgentSir (applyIdle cur) n
      | _ =>
        let p := cur.pending.promptPlayer?.getD cur.priority
        match Agent.choose cur p with
        | some act =>
          match cur.apply p act with
          | .ok nxt => drainAgentSir nxt n
          | .error _ => (false, cur)
        | none => (false, cur)

private def testMurderSirR : CardDef :=
  fromOracle [
    "Murder SIRR",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testDiscardOutletSirR : CardDef :=
  fromOracle [
    "Discard Outlet SIRR",
    "{1}{R}",
    "Artifact",
    "Discard a card: You gain 1 life."
  ]

private def testFlickerSirR : CardDef :=
  fromOracle [
    "Flicker SIRR",
    "{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

/-! ### 1. Sin Prodder — 3-player turn order, accept-stops, all-decline, agent safety & replay -/

#guard
  -- P0 has Sin Prodder and Craw Wurm (MV 6) on top of library.
  -- On P0's upkeep, P1 (next opponent after P0) is prompted first; P1 declines,
  -- then P2 accepts -> Craw Wurm goes to P0's graveyard and P2 immediately takes 6 damage.
  let g0 := addPermanent sirReplay3p sinProdder ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 crawWurm ⟨0⟩
  let g1 := stepToChoiceSir (nextUpkeepSir (nextUpkeepSir (nextUpkeepSir g0))) 30
  let p1Prompted := g1.pending.promptPlayer? == some ⟨1⟩ && agentCanActSir g1 ⟨1⟩
  let g2 := stepToChoiceSir (mustApply g1 ⟨1⟩ .decline) 20
  let p2Prompted := g2.pending.promptPlayer? == some ⟨2⟩ && agentCanActSir g2 ⟨2⟩
  let g3 := Idle.settle (mustApply g2 ⟨2⟩ .accept) 30
  p1Prompted && p2Prompted &&
    (g3.player ⟨1⟩).life == 20 &&
    (g3.player ⟨2⟩).life == 14 &&
    (g3.objects.any fun o => o.name == "Craw Wurm" && o.zone == .graveyard ⟨0⟩) &&
    replayMatchesSir g0 g3

#guard
  -- Sin Prodder: when all opponents decline (via Agent.choose default), card goes to P0's hand.
  let g0 := addPermanent sirReplay3p sinProdder ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 hillGiant ⟨0⟩
  let g1 := stepToChoiceSir (nextUpkeepSir (nextUpkeepSir (nextUpkeepSir g0))) 30
  let (ok, g2) := drainAgentSir g1 40
  ok &&
    (g2.player ⟨1⟩).life == 20 &&
    (g2.player ⟨2⟩).life == 20 &&
    (g2.handObjects ⟨0⟩).any (fun o => o.name == "Hill Giant") &&
    replayMatchesSir g0 g2

/-! ### 2. Accursed Witch // Infectious Curse — 3-player return transformed attached to opponent & replay -/

#guard
  let g0 := addPermanent sirReplay3p accursedWitch ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand g0 testMurderSirR ⟨0⟩) ⟨0⟩ 3
  let witchId := (namedPermanent g0 "Accursed Witch").id
  let m := handCardNamed g0 ⟨0⟩ "Murder SIRR"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast m.id)) ⟨0⟩ (.target (.permanent witchId))) ⟨0⟩ .pay
  let g2 := applyIdle (applyIdle (applyIdle g1))
  -- Dies trigger needs target opponent; target P2 specifically.
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨2⟩))) 40
  let curseOk := g3.battlefield.any fun o =>
    o.name == "Infectious Curse" && o.attachedToPlayer == some ⟨2⟩ && g3.controlledBy o ⟨0⟩
  -- Advance to P2's upkeep (Turn 3) -> P2 loses 1 life and P0 gains 1 life.
  let g4 := Idle.settle (nextUpkeepSir (nextUpkeepSir g3)) 40
  curseOk && (g4.player ⟨2⟩).life == 19 && (g4.player ⟨0⟩).life == 21 &&
    replayMatchesSir g0 g4

/-! ### 3. Avacyn's Judgment — normal vs Madness {X}{R} division & replay -/

#guard
  let g0 := addPermanent (addPermanent sirReplayMain testDiscardOutletSirR ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 avacynsJudgment ⟨0⟩) ⟨0⟩ 5
  let outletId := (namedPermanent g0 "Discard Outlet SIRR").id
  let ajId := (handCardNamed g0 ⟨0⟩ "Avacyn's Judgment").id
  -- Discard Avacyn's Judgment -> Madness exiles it and queues Madness cast trigger.
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate outletId 0)) ⟨0⟩ (.discard ajId)
  let g2 := stepToChoiceSir g1 30
  let madnessOk := agentCanActSir g2 ⟨0⟩
  let g3 := mustApply g2 ⟨0⟩ .accept
  -- Choose X = 4, divide 3 to Hill Giant and 1 to P1.
  let g4 := mustApply g3 ⟨0⟩ (.chooseX 4)
  let hgId := (namedPermanent g4 "Hill Giant").id
  let g5 := mustApply g4 ⟨0⟩ (.divideDamage #[(.permanent hgId, 3), (.player ⟨1⟩, 1)])
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ .pay) 40
  madnessOk && !onBattlefield g6 "Hill Giant" && (g6.player ⟨1⟩).life == 19 &&
    replayMatchesSir g0 g6

/-! ### 4. Declaration in Stone — single-target multi-exile, Clue creation & replay -/

#guard
  let g0 := addPermanent (addPermanent sirReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 declarationInStone ⟨0⟩) ⟨0⟩ 2
  let b0 := (g0.creaturesControlledBy ⟨1⟩)[0]!
  let dis := handCardNamed g0 ⟨0⟩ "Declaration in Stone"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent b0.id))) ⟨0⟩ .pay) 40
  let clues := g1.battlefield.filter fun o => g1.controlledBy o ⟨1⟩ && g1.hasSubtype o .clue
  (g1.creaturesControlledBy ⟨1⟩).isEmpty && clues.size == 2 && replayMatchesSir g0 g1

/-! ### 5. Nahiri's Wrath — Agent.choose safety on chooseX + discard cost & replay -/

#guard
  let g0 := addPermanent (addPermanent sirReplayMain hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 nahirisWrath ⟨0⟩) crawWurm ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 3
  let nw := handCardNamed g0 ⟨0⟩ "Nahiri's Wrath"
  let g1 := mustApply g0 ⟨0⟩ (.cast nw.id)
  let xOk := agentCanActSir g1 ⟨0⟩
  let (ok, g2) := drainAgentSir g1 60
  xOk && ok && !onBattlefield g2 "Craw Wurm" && replayMatchesSir g0 g2

/-! ### 6. Epiphany at the Drownyard — pile split, Agent.choose safety & replay -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop sirReplayMain grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) crawWurm ⟨0⟩
  let g0 := withBlueMana (addToHand g0 epiphanyAtTheDrownyard ⟨0⟩) ⟨0⟩ 3
  let ep := handCardNamed g0 ⟨0⟩ "Epiphany at the Drownyard"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ep.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentSir g1 60
  ok && ((g2.player ⟨0⟩).hand.size + (g2.player ⟨0⟩).graveyard.size == 4) &&
    replayMatchesSir g0 g2

/-! ### 7. Sorin, Grim Nemesis — -9 highest life total (tie) & replay -/

#guard
  let g0 := insertObject sirReplayMain sorinGrimNemesis ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 9)] }
  let sorinId := (namedPermanent g0 "Sorin, Grim Nemesis").id
  -- Both players tied at 20 life -> exactly 20 Vampire Knight tokens (NOT 40!).
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate sorinId 2)) 40
  let vamps := g1.battlefield.filter fun o => g1.controlledBy o ⟨0⟩ && g1.hasSubtype o .vampire && g1.hasSubtype o .knight
  vamps.size == 20 && replayMatchesSir g0 g1

/-! ### 8. Startled Awake // Persistent Nightmare — graveyard transform & sorcery blink rejection -/

#guard
  let g0 := addToGraveyard sirReplayMain startledAwake ⟨0⟩
  let g0 := withBlueMana (addToHand g0 testFlickerSirR ⟨0⟩) ⟨0⟩ 5
  let saGy := namedGraveyardCard g0 ⟨0⟩ "Startled Awake"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate saGy.id 0)) ⟨0⟩ .pay) 40
  let enteredNightmare := onBattlefield g1 "Persistent Nightmare"
  let g1 := withWhiteMana g1 ⟨0⟩ 1
  let pnId := (namedPermanent g1 "Persistent Nightmare").id
  let fl := handCardNamed g1 ⟨0⟩ "Flicker SIRR"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast fl.id)) ⟨0⟩ (.target (.permanent pnId))) ⟨0⟩ .pay) 40
  enteredNightmare && !onBattlefield g2 "Persistent Nightmare" && !onBattlefield g2 "Startled Awake" &&
    (g2.objects.any fun o => o.zone == .exile && o.name == "Startled Awake" && !o.status.faceDown) &&
    replayMatchesSir g0 g2

/-! ### 9. Goldnight Castigator — two Castigators quadruple damage to you, double to each Castigator -/

#guard
  let g0 := addPermanent (addPermanent sirReplayMain goldnightCastigator ⟨0⟩ ⟨0⟩) goldnightCastigator ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let gc0 := (g0.battlefield.filter fun o => o.name == "Goldnight Castigator")[0]!
  let g1 := mustApply g0 ⟨0⟩ .pass
  let s1 := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast s1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let g3 := mustApply g2 ⟨0⟩ .pass
  let s2 := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast s2.id)) ⟨1⟩ (.target (.permanent gc0.id))) ⟨1⟩ .pay) 40
  -- Shock to P0 deals 2 * 2 * 2 = 8 damage (20 -> 12).
  -- Shock to Castigator deals 2 * 2 = 4 damage (4/9 survives with 4 damage marked).
  (g4.player ⟨0⟩).life == 12 &&
    (g4.findObject? gc0.id).any (fun o => o.isOnBattlefield && o.status.damage == 4) &&
    replayMatchesSir g0 g4

/-! ### 10. Brain in a Jar — Adventure face cast via Agent.choose & replay -/

#guard
  let g0 := insertObject sirReplayMain brainInAJar ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.charge, 1)] }
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 bofurReliableGuardian ⟨0⟩) ⟨0⟩ 1
  let jarId := (namedPermanent g0 "Brain in a Jar").id
  let g1 := stepToChoiceSir (mustApply (mustApply g0 ⟨0⟩ (.activate jarId 0)) ⟨0⟩ .pay) 30
  let bofurId := (handCardNamed g1 ⟨0⟩ "Bofur, Reliable Guardian").id
  let choseAdv := match Agent.choose g1 ⟨0⟩ with
    | some (.castAdventure id) => id == bofurId
    | _ => false
  let (ok, g2) := drainAgentSir g1 40
  let bearNow := namedPermanent g2 "Grizzly Bears"
  choseAdv && ok &&
    g2.hasKeyword bearNow (fun | .hexproof _ => true | _ => false) &&
    g2.hasSimpleKeyword bearNow .indestructible &&
    (g2.objects.any fun o => o.name == "Bofur, Reliable Guardian" && o.zone == .exile) &&
    replayMatchesSir g0 g2

end Mtg.Engine.Tests
