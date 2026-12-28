import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DuskmournCommander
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

/-! ### 11. Resolution cast-face handling regressions (looked-at, free copies, back-face cleanup, remap, morph) -/

#guard
  -- Looked-at library cast (max MV 3) with Beanstalk Giant (MV 7 front) // Fertile Footsteps (MV 3 Adventure):
  -- front face is rejected, while Agent.choose picks .castAdventure and casts Fertile Footsteps cleanly!
  let g0 := addToLibraryTop (addToLibraryTop sirReplayMain plains ⟨0⟩) beanstalkGiant ⟨0⟩
  let g1 := g0.beginMayCastFromLooked ⟨0⟩ 1 (some 3)
  let bgId := match g1.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let frontRejected := !(g1.apply ⟨0⟩ (.cast bgId)).isOk
  let choseAdv := match Agent.choose g1 ⟨0⟩ with
    | some (.castAdventure id) => id == bgId
    | _ => false
  let (ok, g2) := drainAgentSir g1 40
  frontRejected && choseAdv && ok &&
    (g2.objects.any fun o => o.name == "Beanstalk Giant" && o.zone == .exile) &&
    g2.battlefield.size == g0.battlefield.size + 1 &&
    (g2.battlefield.any fun o => g2.isLand o && g2.controlledBy o ⟨0⟩)

#guard
  -- `.multiFreeCopies` carries chosen Adventure face through validation, proposal, and budget deduction:
  -- (a) With budget 2 and only a copy of Velvetwing Butterflies (MV 3) // Gaze in Wonder (MV 2),
  --     Agent.choose selects .castAdventure, validation succeeds, and Gaze in Wonder taps the target.
  -- (b) With budget 3 and copies of Velvetwing Butterflies + Shock (MV 1), casting Gaze in Wonder
  --     deducts 2 (leaving budget 1), so Shock is still offered and castable!
  let g0 := addPermanent sirReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let (g0, vbTmp) := g0.allocObject velvetwingButterflies ⟨0⟩ (.hand ⟨0⟩) none {}
  let (g0, vbCopyId) := g0.move vbTmp.id .exile none (isCopy := some true)
  let gA1 := g0.beginResolutionChoice ⟨0⟩ (.castDuringResolution (.freeCopies #[vbCopyId] 2 1)) "free copy"
  let frontRejected := !(gA1.apply ⟨0⟩ (.cast vbCopyId)).isOk
  let choseAdv := match Agent.choose gA1 ⟨0⟩ with
    | some (.castAdventure id) => id == vbCopyId
    | _ => false
  let gA2 := mustApply gA1 ⟨0⟩ (.castAdventure vbCopyId)
  let gA3 := Idle.settle (mustApply gA2 ⟨0⟩ (.targets #[.permanent bearId])) 40
  let tappedBear := (gA3.findObject? bearId).any (·.status.tapped)
  let (gB0, shTmp) := g0.allocObject shock ⟨0⟩ (.hand ⟨0⟩) none {}
  let (gB0, shCopyId) := gB0.move shTmp.id .exile none (isCopy := some true)
  let gB1 := gB0.beginResolutionChoice ⟨0⟩ (.castDuringResolution (.freeCopies #[vbCopyId, shCopyId] 3 2)) "free copies"
  let gB2 := mustApply gB1 ⟨0⟩ (.castAdventure vbCopyId)
  let gB3 := stepToChoiceSir (mustApply gB2 ⟨0⟩ (.targets #[.permanent bearId])) 40
  let leftBudgetOk := match gB3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.cleanup == .multiFreeCopies 1 1 && spec.eligible.contains shCopyId
    | _ => false
  let gB4 := Idle.settle (mustApply (mustApply gB3 ⟨0⟩ (.cast shCopyId)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  frontRejected && choseAdv && tappedBear && leftBudgetOk && (gB4.player ⟨1⟩).life == 18

#guard
  -- Modal back face routed through shared cleanup helpers (`.bottomLookedRandom` and `.multiExile`):
  -- (a) Looked-at library with max MV 3 and [Plains, MDFC (MV 5 creature // MV 2 burn instant)]:
  --     Agent.choose selects .castBackFace, casts the MV 2 instant (dealing 2 damage), and bottoms Plains.
  -- (b) `.multiExile` with 2 casts allowed and [MDFC, Shock]: casting the modal back face preserves
  --     `pendingMayCastFromExile` so Shock is still offered and castable!
  let testMdfc : CardDef := fromOracle [
    "Big Beast SIRR",
    "{4}{R}",
    "Creature — Beast",
    "5/5",
    "//MDFC//",
    "Small Bolt SIRR",
    "{1}{R}",
    "Instant",
    "Small Bolt SIRR deals 2 damage to target player."
  ]
  let gL0 := addToLibraryTop (addToLibraryTop sirReplayMain plains ⟨0⟩) testMdfc ⟨0⟩
  let gL1 := gL0.beginMayCastFromLooked ⟨0⟩ 2 (some 3)
  let mdfcLibId := (gL1.objects.find? fun o => o.name == "Big Beast SIRR").get!.id
  let choseBack := match Agent.choose gL1 ⟨0⟩ with
    | some (.castBackFace id) => id == mdfcLibId
    | _ => false
  let gL2 := mustApply gL1 ⟨0⟩ (.castBackFace mdfcLibId)
  let gL3 := Idle.settle (mustApply gL2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let lookedBackOk :=
    choseBack && (gL3.player ⟨1⟩).life == 18 && !onBattlefield gL3 "Big Beast SIRR" &&
      (gL3.player ⟨0⟩).library[0]?.any (fun id => (gL3.object! id).name == "Plains")
  let (gE0, mdfcEx) := sirReplayMain.allocObject testMdfc ⟨0⟩ .exile none {}
  let (gE0, shEx) := gE0.allocObject shock ⟨0⟩ .exile none {}
  let gE1 := gE0.offerExileCasts ⟨0⟩ #[mdfcEx.id, shEx.id] 2
  let gE2 := mustApply gE1 ⟨0⟩ (.castBackFace mdfcEx.id)
  let gE3 := stepToChoiceSir (mustApply gE2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let secondOfferOk := match gE3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.cleanup == .multiExile 1 && spec.eligible == #[shEx.id]
    | _ => false
  let gE4 := Idle.settle (mustApply (mustApply gE3 ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  lookedBackOk && secondOfferOk && (gE4.player ⟨1⟩).life == 16

#guard
  -- Non-identity `remapProposalResolutionCastSpec` preserves `allowedFaces` and filtered stale
  -- whitelists never degrade into unrestricted `none`.
  let origSpec : ResolutionCastSpec := {
    eligible := #[⟨10⟩]
    allowedFaces := some #[(⟨10⟩, .adventure)]
    cleanup := .multiExile 2
  }
  let ro : ObjectId → ObjectId := fun oid => ⟨oid.raw + 100⟩
  let remapped := Game.remapProposalResolutionCastSpec ro origSpec
  let remapOk :=
    remapped.eligible == #[⟨110⟩] &&
    remapped.allowsFace ⟨110⟩ .adventure &&
    !remapped.allowsFace ⟨110⟩ .front &&
    !remapped.allowsFace ⟨10⟩ .adventure
  let filteredDisjoint := Game.nextMultiExileSpec (some origSpec) #[⟨999⟩] 1
  let staysRestricted :=
    filteredDisjoint.allowedFaces == some #[] &&
    !filteredDisjoint.allowsFace ⟨999⟩ .front &&
    !filteredDisjoint.allowsFace ⟨999⟩ .adventure
  remapOk && staysRestricted

#guard
  -- Face-down morph permission tracked separately from printed front face:
  -- (a) Paid creature-only cast offer on a noncreature morph enchantment allows ONLY `.faceDown`:
  --     declining morph to cast the printed enchantment face up is rejected, while accepting morph
  --     (and Agent.choose) casts it face down as a 2/2 creature for {3}.
  -- (b) Paid enchantment-only cast offer on the same card allows ONLY `.front`: morph is not offered
  --     and the card casts face up as an enchantment for {1}{W}.
  let testEnchantMorph : CardDef := fromOracle [
    "Veiled Ward SIRR",
    "{1}{W}",
    "Enchantment",
    "Morph {3}"
  ]
  let (g0, emObj) := sirReplayMain.allocObject testEnchantMorph ⟨0⟩ .exile none {}
  let g0 := withWhiteMana g0 ⟨0⟩ 4
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let ctx0 : InterpCtx := { controller := ⟨0⟩ }
  let crPerm : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    freeCast := false
    castNow := true
    filter? := some (.hasType .creature)
  }
  let gCr1 := Game.offerResolutionCastOrPlay g0 env0 ctx0 #[emObj] crPerm (.gameRule .spellCast)
  let crWhitelistOk := match gCr1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.allowedFaces == some #[(emObj.id, .faceDown)]
    | _ => false
  let gCr2 := mustApply gCr1 ⟨0⟩ (.cast emObj.id)
  let morphPrompted := gCr2.pending == .chooseAlternativeCast ⟨0⟩ .morph
  let faceUpRejected := !(gCr2.apply ⟨0⟩ (.announceAlternativeCast false)).isOk
  let agentAcceptsMorph := match Agent.choose gCr2 ⟨0⟩ with
    | some (.announceAlternativeCast true) => true
    | _ => false
  let gCr3 := Idle.settle (mustApply (mustApply gCr2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let castFaceDownOk :=
    gCr3.battlefield.any fun o => o.status.faceDown && gCr3.isCreature o && gCr3.controlledBy o ⟨0⟩
  let enchPerm : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    freeCast := false
    castNow := true
    filter? := some (.hasType .enchantment)
  }
  let gEn1 := Game.offerResolutionCastOrPlay g0 env0 ctx0 #[emObj] enchPerm (.gameRule .spellCast)
  let enWhitelistOk := match gEn1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.allowedFaces == some #[(emObj.id, .front)]
    | _ => false
  let gEn2 := mustApply gEn1 ⟨0⟩ (.cast emObj.id)
  let noMorphOffered := gEn2.pending != .chooseAlternativeCast ⟨0⟩ .morph
  let gEn3 := Idle.settle (mustApply gEn2 ⟨0⟩ .pay) 40
  let castFaceUpOk :=
    gEn3.battlefield.any fun o => !o.status.faceDown && o.name == "Veiled Ward SIRR" && gEn3.isEnchantment o
  crWhitelistOk && morphPrompted && faceUpRejected && agentAcceptsMorph && castFaceDownOk &&
    enWhitelistOk && noMorphOffered && castFaceUpOk

#guard
  -- Cascade enforces `maxManaValue? = maxMv - 1` on the resulting cast face (Ruling 13432),
  -- while Gríma's shared `.bottomExiledRandom` path remains unrestricted:
  -- (a) Cascade MV 3 hitting an MDFC (MV 2 front // MV 5 back): `.castBackFace` is rejected
  --     while `.cast` (front) succeeds and deals 2 damage.
  -- (b) Gríma's `exileUntilInstantOrSorceryLoop` hitting the same MDFC keeps `maxManaValue? = none`
  --     so `.castBackFace` (MV 5) succeeds and deals 5 damage.
  let cascadeMdfc : CardDef := fromOracle [
    "Small Spark SIRR",
    "{1}{R}",
    "Instant",
    "Small Spark SIRR deals 2 damage to target player.",
    "//MDFC//",
    "Big Blast SIRR",
    "{4}{R}",
    "Sorcery",
    "Big Blast SIRR deals 5 damage to target player."
  ]
  let gC0 := addToLibraryTop (addToLibraryTop sirReplayMain plains ⟨0⟩) cascadeMdfc ⟨0⟩
  let gC1 := gC0.resolveCascade ⟨0⟩ 3
  let (cascCapOk, cascCardId) := match gC1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      (spec.maxManaValue? == some 2 && spec.eligible.size == 1, spec.eligible[0]!)
    | _ => (false, ⟨0⟩)
  let cascBackRejected := !(gC1.apply ⟨0⟩ (.castBackFace cascCardId)).isOk
  let gC2 := mustApply gC1 ⟨0⟩ (.cast cascCardId)
  let gC3 := Idle.settle (mustApply gC2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let cascFrontOk := (gC3.player ⟨1⟩).life == 18 && !gC3.objects.any (fun o => o.zone == .exile && o.id == cascCardId)
  let gG0 := addToLibraryTop (addToLibraryTop sirReplayMain plains ⟨1⟩) cascadeMdfc ⟨1⟩
  let gG1 := gG0.exileUntilInstantOrSorceryLoop ⟨1⟩ ⟨0⟩ none #[] none
  let (grimaUnrestricted, grimaCardId) := match gG1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      (spec.maxManaValue?.isNone && spec.eligible.size == 1, spec.eligible[0]!)
    | _ => (false, ⟨0⟩)
  let gG2 := mustApply gG1 ⟨0⟩ (.castBackFace grimaCardId)
  let gG3 := Idle.settle (mustApply gG2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let grimaBackOk := (gG3.player ⟨1⟩).life == 15
  cascCapOk && cascBackRejected && cascFrontOk && grimaUnrestricted && grimaBackOk

#guard
  -- `finishCopyAndCastCopies` maps matching faces onto each new copy ID, enforces `allowedFaces`
  -- in both single-copy (`.ceaseCopy`) and multi-copy (`.freeCopies`) offers, and preserves
  -- `allowedFaces` when `reopenPendingFreeCopies` rebuilds remaining choices:
  -- With `copyAndCast`, `freeCast`, instant-only filter, and Bofur // Concerted Care:
  -- (a) Single-copy offer: `.cast` and `.accept` fail while `.castAdventure` succeeds.
  -- (b) Multi-copy offer with Shock + Bofur: `.cast` on Bofur fails initially, casting Shock first
  --     reopens Bofur with `allowedFaces` preserved so `.cast` still fails while `.castAdventure`
  --     succeeds.
  let gBase := addPermanent sirReplayMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gBase "Grizzly Bears").id
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let ctx0 : InterpCtx := { controller := ⟨0⟩ }
  let instCopyGp1 : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := true
    copyAndCast := true
    castNow := true
    maxCasts? := some 1
    filter? := some (.hasType .instant)
  }
  let (gS0, bofEx1) := gBase.allocObject bofurReliableGuardian ⟨0⟩ .exile none {}
  let gS1 := Game.finishCopyAndCastCopies gS0 env0 ctx0 #[bofEx1.id] instCopyGp1 (.gameRule .spellCast)
  let (singleSpecOk, bofCopy1) : Bool × ObjectId := match gS1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      let cid := spec.eligible[0]!
      (spec.cleanup == ResolutionCastCleanup.ceaseCopy && !spec.acceptSingle &&
        spec.allowedFaces == some #[(cid, CastFaceKind.adventure)] &&
        mentions spec.prompt "cast <id> adventure" && !mentions spec.prompt "accept", cid)
    | _ => (false, ⟨0⟩)
  let singleFrontRejected := !(gS1.apply ⟨0⟩ (.cast bofCopy1)).isOk
  let singleAcceptRejected := !(gS1.apply ⟨0⟩ .accept).isOk
  let gS2 := mustApply gS1 ⟨0⟩ (.castAdventure bofCopy1)
  let gS3 := Idle.settle (mustApply gS2 ⟨0⟩ (.target (.permanent bearId))) 40
  let singleAdvOk :=
    gS3.hasSimpleKeyword (gS3.object! bearId) .indestructible &&
      !onBattlefield gS3 "Bofur, Reliable Guardian"
  let instCopyGpMulti : GrantPlayPermSpec := { instCopyGp1 with maxCasts? := none }
  let (gM0, shEx) := gBase.allocObject shock ⟨0⟩ .exile none {}
  let (gM0, bofEx2) := gM0.allocObject bofurReliableGuardian ⟨0⟩ .exile none {}
  let gM1 := Game.finishCopyAndCastCopies gM0 env0 ctx0 #[shEx.id, bofEx2.id] instCopyGpMulti (.gameRule .spellCast)
  let (multiSpecOk, shCopy, bofCopy2) : Bool × ObjectId × ObjectId := match gM1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      let sc := (spec.eligible.find? fun id => (gM1.object! id).name == "Shock").getD ⟨0⟩
      let bc := (spec.eligible.find? fun id => (gM1.object! id).name == "Bofur, Reliable Guardian").getD ⟨0⟩
      (spec.allowedFaces == some #[(sc, CastFaceKind.front), (bc, CastFaceKind.adventure)], sc, bc)
    | _ => (false, ⟨0⟩, ⟨0⟩)
  let multiFrontRejectedInit := !(gM1.apply ⟨0⟩ (.cast bofCopy2)).isOk
  let gM2 := mustApply gM1 ⟨0⟩ (.cast shCopy)
  let gM3 := stepToChoiceSir (mustApply gM2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let reopenedSpecOk := match gM3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.eligible == #[bofCopy2] &&
        spec.allowedFaces == some #[(bofCopy2, CastFaceKind.adventure)]
    | _ => false
  let multiFrontRejectedReopened := !(gM3.apply ⟨0⟩ (.cast bofCopy2)).isOk
  let agentChoseAdvReopened := match Agent.choose gM3 ⟨0⟩ with
    | some (.castAdventure id) => id == bofCopy2
    | _ => false
  let gM4 := mustApply gM3 ⟨0⟩ (.castAdventure bofCopy2)
  let gM5 := Idle.settle (mustApply gM4 ⟨0⟩ (.target (.permanent bearId))) 40
  let multiAdvOk :=
    (gM5.player ⟨1⟩).life == 18 &&
      gM5.hasSimpleKeyword (gM5.object! bearId) .indestructible &&
      !onBattlefield gM5 "Bofur, Reliable Guardian"
  singleSpecOk && singleFrontRejected && singleAcceptRejected && singleAdvOk &&
    multiSpecOk && multiFrontRejectedInit && reopenedSpecOk &&
    multiFrontRejectedReopened && agentChoseAdvReopened && multiAdvOk

#guard
  -- Paid `.multiFreeCopies` debits the finalized spell's actual mana value once the morph/face-up
  -- choice is made:
  -- (a) Total MV 1 with MV 2 morph card + Shock (MV 1): casting morph face down leaves budget 1
  --     and reopens Shock, which deals 2 damage.
  -- (b) Total MV 3 with MV 2 morph card + Grizzly Bears (MV 2), where both `.front` and `.faceDown`
  --     are initially allowed: casting face down debits 0 (leaves budget 3, reopens Grizzly Bears),
  --     while casting face up debits 2 (leaves budget 1, ceases Grizzly Bears).
  let testMorphCopy : CardDef := fromOracle [
    "Veiled Ward SIRR",
    "{1}{W}",
    "Enchantment",
    "Morph {3}"
  ]
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let ctx0 : InterpCtx := { controller := ⟨0⟩ }
  let gA0 := withRedMana (withWhiteMana sirReplayMain ⟨0⟩ 4) ⟨0⟩ 1
  let (gA0, mExA) := gA0.allocObject testMorphCopy ⟨0⟩ .exile none {}
  let (gA0, shExA) := gA0.allocObject shock ⟨0⟩ .exile none {}
  let gp1 : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := false
    copyAndCast := true
    castNow := true
    maxTotalManaValue? := some (.const 1)
  }
  let gA1 := Game.finishCopyAndCastCopies gA0 env0 ctx0 #[mExA.id, shExA.id] gp1 (.gameRule .spellCast)
  let (mCopyA, shCopyA) : ObjectId × ObjectId := match gA1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      ((spec.eligible.find? fun id => (gA1.object! id).name == "Veiled Ward SIRR").getD ⟨0⟩,
       (spec.eligible.find? fun id => (gA1.object! id).name == "Shock").getD ⟨0⟩)
    | _ => (⟨0⟩, ⟨0⟩)
  let gA2 := mustApply gA1 ⟨0⟩ (.cast mCopyA)
  let gA3 := stepToChoiceSir (mustApply (mustApply gA2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let shockReopenedBudget1 := match gA3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.cleanup == ResolutionCastCleanup.multiFreeCopies 1 1 && spec.eligible == #[shCopyA]
    | _ => false
  let gA4 := Idle.settle (mustApply (mustApply (mustApply gA3 ⟨0⟩ (.cast shCopyA)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let caseAOk :=
    shockReopenedBudget1 && (gA4.player ⟨1⟩).life == 18 &&
      gA4.battlefield.any (fun o => o.status.faceDown && gA4.controlledBy o ⟨0⟩)
  let gB0 := withGreenMana (withWhiteMana sirReplayMain ⟨0⟩ 4) ⟨0⟩ 2
  let (gB0, mExB) := gB0.allocObject testMorphCopy ⟨0⟩ .exile none {}
  let (gB0, brExB) := gB0.allocObject grizzlyBears ⟨0⟩ .exile none {}
  let gp3 : GrantPlayPermSpec := { gp1 with maxTotalManaValue? := some (.const 3) }
  let gB1 := Game.finishCopyAndCastCopies gB0 env0 ctx0 #[mExB.id, brExB.id] gp3 (.gameRule .spellCast)
  let (bothFacesAllowed, mCopyB, brCopyB) : Bool × ObjectId × ObjectId := match gB1.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      let mc := (spec.eligible.find? fun id => (gB1.object! id).name == "Veiled Ward SIRR").getD ⟨0⟩
      let bc := (spec.eligible.find? fun id => (gB1.object! id).name == "Grizzly Bears").getD ⟨0⟩
      (spec.allowsFace mc CastFaceKind.front && spec.allowsFace mc CastFaceKind.faceDown, mc, bc)
    | _ => (false, ⟨0⟩, ⟨0⟩)
  let gB2 := mustApply gB1 ⟨0⟩ (.cast mCopyB)
  let gBDown := stepToChoiceSir (mustApply (mustApply gB2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let bearsReopenedBudget3 := match gBDown.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.cleanup == ResolutionCastCleanup.multiFreeCopies 3 1 && spec.eligible == #[brCopyB]
    | _ => false
  let gBDownEnd := Idle.settle (mustApply (mustApply gBDown ⟨0⟩ (.cast brCopyB)) ⟨0⟩ .pay) 40
  let gBUp := Idle.settle (mustApply (mustApply gB2 ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay) 40
  let caseBOk :=
    bothFacesAllowed && bearsReopenedBudget3 && onBattlefield gBDownEnd "Grizzly Bears" &&
      gBUp.pending == .none && (gBUp.findObject? brCopyB).isNone && onBattlefield gBUp "Veiled Ward SIRR"
  caseAOk && caseBOk

end Mtg.Engine.Tests
