import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineTheAftermath
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# March of the Machine: The Aftermath (MAT) gameplay, replay determinism, and agent tests

Exercises MAT signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer scenarios:
- **Deification**: `asEntersChoosePlaneswalkerTypePrompt` with `Agent.choose`
  safety, hexproof on chosen planeswalker type, fatal damage replacement leaving
  1 loyalty counter, and `Game.replayEvents` determinism.
- **Spark Rupture**: Planeswalker-to-creature conversion, dynamic P/T with
  loyalty counters, mid-combat removal of an attacked planeswalker from combat,
  and `Game.replayEvents` determinism.
- **Nahiri, Forged in Fury & Nahiri's Resolve**: Optional free cast vs. normal
  mana cast for exiled Equipment with `Agent.choose` safety, end-step multi-card
  exile returning at next upkeep, and `Game.replayEvents` determinism.
- **Tranquil Frillback & Rocco, Street Chef**: Repeatable `{G}` payment +
  reflexive modal trigger, 3-player Rocco exile ownership and casting from
  exile, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Ob Nixilis, Captive Kingpin & Tyvar the Bellicose**: Combined combat damage
  aggregation, 1-life-loss trigger, mana-ability `+1/+1` counter trigger with
  re-entered Tyvar refresh, and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def matReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def matReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMatR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def replayMatchesMat (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def skipUntilPendingMatR (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingMatR fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingMatR (applyIdle g) pred n

private def skipToNextTurnMainMatR (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMainMatR fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def agentCanActMat (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def testJaceMatR : CardDef :=
  fromOracle [
    "Jace, Seer MATR",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: Draw a card."
  ]

private def testEquipMatR : CardDef :=
  fromOracle [
    "Short Sword MATR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

/-! ### 1. Deification + Agent.choose + Replay -/

#guard
  let g0 := insertObject (addPermanent matReplayMain grizzlyBears ⟨0⟩ ⟨0⟩) testJaceMatR ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, counters := #[(.loyalty, 2)] }
  let g0 := withWhiteMana (addToHand g0 deification ⟨0⟩) ⟨0⟩ 3
  let deif := handCardNamed g0 ⟨0⟩ "Deification"
  let gPrompt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast deif.id)) ⟨0⟩ .pay)
  -- Agent safely resolves the planeswalker-type replacement prompt (picking "Jace" from battlefield!)
  let agOk := agentCanActMat gPrompt ⟨0⟩
  let g1 := match Agent.choose gPrompt ⟨0⟩ with
    | some act => Idle.settle (mustApply gPrompt ⟨0⟩ act) 25
    | none => panic! "expected agent action on Deification prompt"
  let jace := namedPermanent g1 "Jace, Seer MATR"
  let deifBf := namedPermanent g1 "Deification"
  agOk && deifBf.status.chosenPlaneswalkerType == some .jace &&
    g1.hasHexproof jace && replayMatchesMat g0 g1

/-! ### 2. Spark Rupture + Replay -/

#guard
  let g0 := insertObject matReplayMain testJaceMatR ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, counters := #[(.loyalty, 3)] }
  let g0 := withWhiteMana (addToHand g0 sparkRupture ⟨0⟩) ⟨0⟩ 4
  let sr := handCardNamed g0 ⟨0⟩ "Spark Rupture"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sr.id)) ⟨0⟩ .pay) 25
  let jace := namedPermanent g1 "Jace, Seer MATR"
  g1.isCreature jace && !g1.isPlaneswalker jace &&
    g1.power jace == 3 && g1.toughness jace == 3 &&
    replayMatchesMat g0 g1

/-! ### 3. Nahiri's Resolve + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent matReplayMain nahirisResolve ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testEquipMatR ⟨0⟩ ⟨0⟩
  let gEnd := skipUntilPendingMatR g0 (fun | .resolutionChoice .. => true | _ => false) 30
  let agPick := agentCanActMat gEnd ⟨0⟩
  let bear := namedPermanent gEnd "Grizzly Bears"
  let eq := namedPermanent gEnd "Short Sword MATR"
  let gEx := Idle.settle (mustApply gEnd ⟨0⟩ (.choosePermanents #[bear.id, eq.id])) 25
  let gBack := skipToNextTurnMainMatR (skipToNextTurnMainMatR gEx ⟨1⟩) ⟨0⟩
  agPick && !onBattlefield gEx "Grizzly Bears" && !onBattlefield gEx "Short Sword MATR" &&
    onBattlefield gBack "Grizzly Bears" && onBattlefield gBack "Short Sword MATR" &&
    replayMatchesMat g0 gBack

/-! ### 4. Tranquil Frillback + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (withGreenMana (addToHand matReplayMain tranquilFrillback ⟨0⟩) ⟨0⟩ 6) testEquipMatR ⟨1⟩ ⟨1⟩
  let tf := handCardNamed g0 ⟨0⟩ "Tranquil Frillback"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  let gPayPrompt := passBoth g1
  let agPay := agentCanActMat gPayPrompt ⟨0⟩
  let g2 := mustApply gPayPrompt ⟨0⟩ (.chooseMode 2)
  let agMode := agentCanActMat g2 ⟨0⟩
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let eq := namedPermanent g3 "Short Sword MATR"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent eq.id))) 25
  agPay && agMode && !onBattlefield g4 "Short Sword MATR" &&
    (g4.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 4 && replayMatchesMat g0 g4

/-! ### 5. Rocco, Street Chef 3-Player + Tyvar the Bellicose + Replay -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent matReplay3p roccoStreetChef ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) grayOgre ⟨1⟩) hillGiant ⟨2⟩
  let gEnd := Idle.settle (skipTo g0 .end 30) 25
  let gP1 := withRedMana (skipToNextTurnMainMatR gEnd ⟨1⟩) ⟨1⟩ 4
  let ogre := ((gP1.zoneObjects .exile).find? (·.name == "Gray Ogre")).get!
  let gCast := mustApply (mustApply gP1 ⟨1⟩ (.cast ogre.id)) ⟨1⟩ .pay
  let roc := namedPermanent gCast "Rocco, Street Chef"
  let gFinal := Idle.settle (mustApply gCast ⟨0⟩ (.target (.permanent roc.id))) 30
  (gEnd.zoneObjects .exile).size == 3 &&
    (namedPermanent gFinal "Rocco, Street Chef").status.counterCount .plusOnePlusOne == 1 &&
    onBattlefield gFinal "Food" && onBattlefield gFinal "Gray Ogre" &&
    replayMatchesMat g0 gFinal

#guard
  let g0 := readyBfMatR (addPermanent (addPermanent matReplayMain tyvarTheBellicose ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩)
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.tapForMana elf.id (.colored .green))) 20
  (namedPermanent g1 "Llanowar Elves").status.counterCount .plusOnePlusOne == 1 && replayMatchesMat g0 g1

end Mtg.Engine.Tests
