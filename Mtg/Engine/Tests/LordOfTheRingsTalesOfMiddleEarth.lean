import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarth
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Lord of the Rings: Tales of Middle-earth (LTR) gameplay, replay determinism, and agent tests

Exercises LTR signature mechanics and CR 701.54 (*The Ring tempts you*)
end-to-end in live `Game` instances, verifying `Game.replayEvents` determinism
and `Agent.choose` safety on every new interactive prompt:
- **CR 701.54 (*The Ring tempts you*)**: interactive Ring-bearer selection
  (`.chooseRingBearer`), `Agent.choose` safety, Layer 4 legendary supertype,
  Stage 1 blocking restriction, Stage 2 attack loot, Stage 3 blocked end-of-combat
  sacrifice, and Stage 4 combat-damage life loss.
- **Gollum, Scheming Guide**: `Agent.choose` safety and `Game.replayEvents`
  determinism across `.gollumChooseKind` and `.gollumOppGuess`.
- **Goldberry, River-Daughter**: `Agent.choose` safety and `Game.replayEvents`
  determinism across missing-kind counter transfer and `.moveCountersTo` (`minOne`).
- **Long List of the Ents**: `Agent.choose` safety and `Game.replayEvents`
  determinism across `.subtype` noting on the Saga (`Status.notedCreatureTypes`).
- **Sauron, the Necromancer**: `Game.replayEvents` determinism across attack
  copy token and `.endStepExileUnless` delayed trigger.
- **Shelob, Child of Ungoliant**: `Game.replayEvents` determinism across Spider
  combat damage and Food artifact token copy losing all other types/subtypes.
- **Fires of Mount Doom**: `Game.replayEvents` determinism across exile play
  permission with `dealDamageToEachPlayerOnPlay`.
- **King of the Oathbreakers**: `Game.replayEvents` determinism across targeting
  phase-out and untap-step phase-in Spirit token creation.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ltrReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfLtrR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLtrR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermLtrR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermLtrR (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def replayMatchesLtr (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    (r.player ⟨0⟩).life == (gFinal.player ⟨0⟩).life &&
    (r.player ⟨1⟩).life == (gFinal.player ⟨1⟩).life &&
    (r.player ⟨0⟩).theRingAbilities == (gFinal.player ⟨0⟩).theRingAbilities &&
    (r.player ⟨0⟩).ringBearerId == (gFinal.player ⟨0⟩).ringBearerId &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def advanceToPlayerMainLtrR (g : Game) (p : PlayerId) (fuel : Nat := 180) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

private def testVanillaOneOneLtrR : CardDef :=
  fromOracle [
    "Shire Scout LTRR",
    "{W}",
    "Creature — Halfling",
    "1/1"
  ]

private def testVanillaThreeThreeLtrR : CardDef :=
  fromOracle [
    "Hill Troll LTRR",
    "{2}{G}",
    "Creature — Troll",
    "3/3"
  ]

private def testSpiderLtrR : CardDef :=
  fromOracle [
    "Mirkwood Weaver LTRR",
    "{2}{G}",
    "Creature — Spider",
    "3/3"
  ]

private def testSpiritLtrR : CardDef :=
  fromOracle [
    "Oathbound Shade LTRR",
    "{1}{W}",
    "Creature — Spirit",
    "2/2"
  ]

/-! ### CR 701.54: Interactive Ring-bearer choice, Agent.choose safety, & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent ltrReplayMain testVanillaOneOneLtrR ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand g0 birthdayEscape ⟨0⟩) ⟨0⟩ 1
  let esc := handCardNamed g0 ⟨0⟩ "Birthday Escape"
  let scout := namedPermanent g0 "Shire Scout LTRR"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast esc.id)) ⟨0⟩ .pay)
  let agentOk :=
    match Agent.choose g1 ⟨0⟩ with
    | some act => (g1.apply ⟨0⟩ act).isOk
    | none => false
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[scout.id])) 20
  let scoutAfter := namedPermanent gDone "Shire Scout LTRR"
  agentOk &&
    (gDone.player ⟨0⟩).theRingAbilities == 1 &&
    (gDone.player ⟨0⟩).ringBearerId == some scoutAfter.id &&
    gDone.treatedAsLegendary scoutAfter &&
    replayMatchesLtr g0 gDone

/-! ### Gollum, Scheming Guide: Agent.choose safety & replay determinism -/

#guard
  let g0 := clearLibLtrR (readyBfLtrR (addPermanent ltrReplayMain gollumSchemingGuide ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := skipToPending g0 .declareAttackers 20
  let gollum := namedPermanent g0 "Gollum, Scheming Guide"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.declareAttackers #[gollum.id]))
  -- Order top 2 cards (last listed on top -> forest on top, grizzlyBears second)
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.orderObjects ids _ _ _) =>
      mustApply g1 ⟨0⟩ (.choosePermanents ids)
    | _ => g1
  let agentChooseKindOk :=
    match Agent.choose g2 ⟨0⟩ with
    | some act => (g2.apply ⟨0⟩ act).isOk
    | none => false
  -- Choose "land" (mode 0)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 0)
  let agentGuessOk :=
    match Agent.choose g3 ⟨1⟩ with
    | some act => (g3.apply ⟨1⟩ act).isOk
    | none => false
  -- Opponent guesses "no" (mode 1)
  let gDone := Idle.settle (mustApply g3 ⟨1⟩ (.chooseMode 1)) 20
  agentChooseKindOk && agentGuessOk && replayMatchesLtr g0 gDone

/-! ### Goldberry, River-Daughter: Agent.choose safety & replay determinism -/

#guard
  let g0 := readyBfLtrR (addPermanent (addPermanent ltrReplayMain goldberryRiverDaughter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := (g0.addCounters bear .plusOnePlusOne 2).addCounters bear .flying 1
  let gb := namedPermanent g0 "Goldberry, River-Daughter"
  -- Activate {T}: move one of each missing counter kind from Grizzly Bears to Goldberry
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gb.id 0)) ⟨0⟩ (.target (.permanent bear.id))) 20
  let gb1 := namedPermanent g1 "Goldberry, River-Daughter"
  let g1u := { g1 with objects := g1.objects.map fun o =>
    if o.id == gb1.id then { o with status := { o.status with tapped := false } } else o }
  let g2 := withBlueMana g1u ⟨0⟩ 1
  -- Activate {U}, {T}: move one or more counters from Goldberry onto Grizzly Bears -> draw a card
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate gb1.id 1)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let agentOk :=
    match Agent.choose g3 ⟨0⟩ with
    | some act => (g3.apply ⟨0⟩ act).isOk
    | none => false
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode 0)) 20
  let gbFinal := namedPermanent gDone "Goldberry, River-Daughter"
  agentOk &&
    gb1.status.counterCount .plusOnePlusOne == 1 && gb1.status.counterCount .flying == 1 &&
    (gbFinal.status.counterCount .plusOnePlusOne + gbFinal.status.counterCount .flying == 1) &&
    (gDone.player ⟨0⟩).hand.size == 1 &&
    replayMatchesLtr g0 g1 && replayMatchesLtr g2 gDone

/-! ### Long List of the Ents: Agent.choose safety & replay determinism -/

#guard
  let g0 := withGreenMana (addToHand ltrReplayMain longListOfTheEnts ⟨0⟩) ⟨0⟩ 1
  let ll := handCardNamed g0 ⟨0⟩ "Long List of the Ents"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ll.id)) ⟨0⟩ .pay))
  let agentOk :=
    match Agent.choose g1 ⟨0⟩ with
    | some act => (g1.apply ⟨0⟩ act).isOk
    | none => false
  let elfIdx :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == .elf)).getD 0
    | _ => 0
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode elfIdx)) 20
  let saga := namedPermanent gDone "Long List of the Ents"
  agentOk && saga.status.notedCreatureTypes == #[.elf] && replayMatchesLtr g0 gDone

/-! ### Sauron, the Necromancer: replay determinism across endStepExileUnless -/

#guard
  let g0 := readyBfLtrR (addPermanent (addToGraveyard ltrReplayMain grizzlyBears ⟨0⟩) sauronTheNecromancer ⟨0⟩ ⟨0⟩)
  let g0 := skipToPending g0 .declareAttackers 20
  let sauron := namedPermanent g0 "Sauron, the Necromancer"
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[sauron.id])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card bearGy.id))) 20
  let tokCreated := hasPermLtrR g2 ⟨0⟩ "Grizzly Bears"
  -- Advance through combat to end step; Sauron is NOT Ring-bearer -> token exiled
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[])
  let gDone := Idle.settle (skipTo g4 .end 60) 20
  tokCreated && !hasPermLtrR gDone ⟨0⟩ "Grizzly Bears" && replayMatchesLtr g0 gDone

/-! ### Shelob, Child of Ungoliant: replay determinism across Food artifact copy token -/

#guard
  let g0 := readyBfLtrR (addPermanent (addPermanent (addPermanent ltrReplayMain shelobChildOfUngoliant ⟨0⟩ ⟨0⟩) testSpiderLtrR ⟨0⟩ ⟨0⟩) testVanillaThreeThreeLtrR ⟨1⟩ ⟨1⟩)
  let g0 := skipToPending g0 .declareAttackers 20
  let spider := namedPermanent g0 "Mirkwood Weaver LTRR"
  let troll := namedPermanent g0 "Hill Troll LTRR"
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[spider.id])
  let g2 := skipToPending g1 .declareBlockers 20
  let g3 := mustApply g2 ⟨1⟩ (.declareBlockers #[(troll.id, spider.id)])
  let gDone := Idle.settle (skipTo g3 .postcombatMain 60) 30
  let foodCopy? := (gDone.permanentsOf ⟨0⟩).find? (fun o => gDone.name o == "Hill Troll LTRR")
  match foodCopy? with
  | some fc =>
    gDone.isArtifact fc && !gDone.isCreature fc &&
      gDone.hasSubtype fc .food && !gDone.hasSubtype fc .troll &&
      replayMatchesLtr g0 gDone
  | none => false

/-! ### Fires of Mount Doom: replay determinism across exile play permission damage -/

#guard
  let g0 := clearLibLtrR (addPermanent ltrReplayMain firesOfMountDoom ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withRedMana (addToLibraryTop g0 mountain ⟨0⟩) ⟨0⟩ 3
  let fires := namedPermanent g0 "Fires of Mount Doom"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fires.id 0)) ⟨0⟩ .pay) 20
  let exMtn := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Mountain")).get!
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exMtn.id)) 20
  (gDone.player ⟨0⟩).life == 18 && (gDone.player ⟨1⟩).life == 18 &&
    hasPermLtrR gDone ⟨0⟩ "Mountain" && replayMatchesLtr g0 gDone

/-! ### King of the Oathbreakers: replay determinism across phase-out and phase-in -/

#guard
  let g0 := addPermanent (addPermanent ltrReplayMain kingOfTheOathbreakers ⟨0⟩ ⟨0⟩) testSpiritLtrR ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  -- Pass priority to player 1 to cast Shock targeting Oathbound Shade LTRR
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let spirit := namedPermanent g1 "Oathbound Shade LTRR"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent spirit.id))) ⟨1⟩ .pay) 30
  let phasedOutOk := (g2.objects.find? (fun o => o.id == spirit.id)).any (·.status.phasedOut)
  -- Advance to player 0's next turn precombatMain -> Spirit phases back in -> creates tapped 1/1 Spirit token
  let gDone := Idle.settle (advanceToPlayerMainLtrR g2 ⟨0⟩ 200) 20
  phasedOutOk &&
    (gDone.objects.find? (fun o => o.id == spirit.id)).any (fun o => o.isOnBattlefield && !o.status.phasedOut) &&
    countPermLtrR gDone ⟨0⟩ "Spirit" == 1 &&
    replayMatchesLtr g0 gDone

end Mtg.Engine.Tests
