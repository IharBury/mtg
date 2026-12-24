import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DoctorWho
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Magic: The Gathering—Doctor Who (WHO) gameplay, replay determinism, and agent tests

Exercises WHO signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer leave/concession handling:
- **Davros, Dalek Creator** & **The Valeyard**: villainous choice (CR 701.55)
  with extra choice doubling, `Agent.choose` safety, `Game.replayEvents`
  determinism, and 3-player mid-choice concession handling.
- **The Seventh Doctor**: `.seventhDoctorGuess` attack trigger with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **The Toymaker's Trap**: `.toymakersTrapGuess` upkeep trigger with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **Cyber Conversion**: Layer 1b face-down 2/2 Cyberman artifact creature and
  `Game.replayEvents` determinism.
- **Out of Time**: untap + phase out until source leaves battlefield, skipping
  untap-step phase-in, phasing back in on leave, and `Game.replayEvents`
  determinism.
- **Me, the Immortal**: counter retention across graveyard zone transitions and
  `Game.replayEvents` determinism.
- **River Song**: bottom-of-library draw replacement and `Game.replayEvents`
  determinism.
- **Weeping Angel**: combat damage prevention + shuffle into owner's library and
  `Game.replayEvents` determinism.
- **Temple of Atropos**: 3-player turn-order reversal (`turnOrderReversed`) and
  `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def whoReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def whoReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfWhoR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibWhoR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def replayMatchesWho (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnOrderReversed == gFinal.turnOrderReversed &&
    r.over == gFinal.over

private def agentCanActWho (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def passAll3WhoR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def hasInHandWhoR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInGyWhoR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).graveyard.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def testBolt3WhoR : CardDef :=
  fromOracle [
    "Tri-Bolt WHOR",
    "{R}",
    "Instant",
    "Tri-Bolt WHOR deals 3 damage to target player."
  ]

private def testFourFourWhoR : CardDef :=
  fromOracle [
    "Golem WHOR",
    "{4}",
    "Artifact Creature — Golem",
    "4/4"
  ]

/-! ### Davros, Dalek Creator + The Valeyard: Villainous Choice + Agent.choose + Replay + Concession -/

#guard
  let g0 := addPermanent (addPermanent whoReplay3p davrosDalekCreator ⟨0⟩ ⟨0⟩) theValeyard ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨1⟩) forest ⟨1⟩
  let g0 := addToHand (addToHand g0 testBolt3WhoR ⟨0⟩) testBolt3WhoR ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 4
  -- Deal 3 damage to P1 and P2 so both lost 3+ life this turn
  let b1 := handCardNamed g0 ⟨0⟩ "Tri-Bolt WHOR"
  let g1 := passAll3WhoR (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let b2 := handCardNamed g1 ⟨0⟩ "Tri-Bolt WHOR"
  let g2 := passAll3WhoR (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.player ⟨2⟩))) ⟨0⟩ .pay)
  -- Advance to P0's end step -> Davros trigger creates a 3/3 Dalek and prompts P1 (twice via The Valeyard!) then P2
  let gEnd := skipTo g2 .end 40
  let gPrompt := passAll3WhoR gEnd
  let ag1 := agentCanActWho gPrompt ⟨1⟩
  -- P1 chooses option 0 ("You draw a card") twice via The Valeyard
  let gAfterP1First := mustApply gPrompt ⟨1⟩ (.chooseMode 0)
  let ag1b := agentCanActWho gAfterP1First ⟨1⟩
  let gAfterP1 := mustApply gAfterP1First ⟨1⟩ (.chooseMode 0)
  let ag2 := agentCanActWho gAfterP1 ⟨2⟩
  -- Test both normal completion and P2 conceding mid-villainous-choice!
  let gDone := Idle.settle (mustApply (mustApply gAfterP1 ⟨2⟩ (.chooseMode 0)) ⟨2⟩ (.chooseMode 0)) 20
  let gConc := Idle.settle (mustApply gAfterP1 ⟨2⟩ .concede) 20
  ag1 && ag1b && ag2 &&
    (gDone.player ⟨0⟩).hand.size == 4 &&
    gDone.battlefield.any (fun o => gDone.name o == "Dalek") &&
    replayMatchesWho g0 gDone &&
    !gConc.over && gConc.pending == .none &&
    replayMatchesWho g0 gConc

/-! ### The Seventh Doctor: attack trigger (wrong guess grants free cast, empty hand investigates) & replay determinism -/

#guard
  let g0 := readyBfWhoR (addPermanent whoReplayMain theSeventhDoctor ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 testFourFourWhoR ⟨0⟩
  let doc := namedPermanent g0 "The Seventh Doctor"
  let gAtkStep := skipToPending g0 .declareAttackers 20
  let g1 := mustApply gAtkStep ⟨0⟩ (.declareAttackers #[doc.id])
  let gDone := Idle.settle (passBoth g1) 25
  -- Also verify attacking with empty hand investigates (creates Clue token)
  let gE0 := readyBfWhoR (addPermanent whoReplayMain theSeventhDoctor ⟨0⟩ ⟨0⟩)
  let docE := namedPermanent gE0 "The Seventh Doctor"
  let gEDone := Idle.settle (passBoth (mustApply (skipToPending gE0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[docE.id]))) 25
  let golemCard := handCardNamed gDone ⟨0⟩ "Golem WHOR"
  !(gDone.activePlayPermissions golemCard).isEmpty &&
    onBattlefield gEDone "Clue" &&
    replayMatchesWho g0 gDone && replayMatchesWho gE0 gEDone

/-! ### The Toymaker's Trap: upkeep trigger records chosen number, drains opponent, draws card & replay determinism -/

#guard
  let g0 := addPermanent whoReplayMain theToymakersTrap ⟨0⟩ ⟨0⟩
  -- Advance past P0's turn and P1's turn to P0's next upkeep
  let gEnd0 := skipTo g0 .end 40
  let gEnd1 := skipTo (passBoth gEnd0) .end 40
  let gUpk := skipTo (passBoth gEnd1) .upkeep 40
  let p1LifeBefore := (gUpk.player ⟨1⟩).life
  let p0HandBefore := (gUpk.player ⟨0⟩).hand.size
  let gDone := Idle.settle gUpk 25
  let trap := namedPermanent gDone "The Toymaker's Trap"
  trap.status.chosenNames.contains "5" &&
    (gDone.player ⟨1⟩).life == p1LifeBefore - 5 &&
    (gDone.player ⟨0⟩).hand.size == p0HandBefore + 1 &&
    replayMatchesWho g0 gDone

/-! ### Cyber Conversion: Layer 1b face-down 2/2 Cyberman & replay determinism -/

#guard
  let g0 := addPermanent whoReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 cyberConversion ⟨0⟩) ⟨0⟩ 3
  let bear := namedPermanent g0 "Grizzly Bears"
  let cc := handCardNamed g0 ⟨0⟩ "Cyber Conversion"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 20
  let cyber := gDone.object! bear.id
  cyber.status.faceDown && cyber.status.faceDownCyberman &&
    gDone.name cyber == "" &&
    gDone.isArtifact cyber && gDone.isCreature cyber &&
    gDone.hasSubtype cyber (CardSubtype.ofName "Cyberman") &&
    gDone.power cyber == 2 && gDone.toughness cyber == 2 &&
    replayMatchesWho g0 gDone

/-! ### Out of Time: phase out until source leaves + replay determinism -/

#guard
  let g0 := addPermanent whoReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 outOfTime ⟨0⟩) ⟨0⟩ 4
  let bear := namedPermanent g0 "Grizzly Bears"
  let oot := handCardNamed g0 ⟨0⟩ "Out of Time"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast oot.id)) ⟨0⟩ .pay) 25
  let bearPhased := (g1.object! bear.id).status.phasedOut
  let ootPerm := namedPermanent g1 "Out of Time"
  let ootTime := ootPerm.status.counterCount .time == 1
  -- Advance into P1's precombat main: Grizzly Bears must STILL be phased out!
  let gP1Main := skipTo g1 .precombatMain 40
  let stillPhased := (gP1Main.object! bear.id).status.phasedOut
  -- When Out of Time leaves the battlefield, Grizzly Bears immediately phases back in!
  let gLeft := gP1Main.moveToOwnerGraveyard (namedPermanent gP1Main "Out of Time") "destroyed"
  let phasedBackIn := !(gLeft.object! bear.id).status.phasedOut
  bearPhased && ootTime && stillPhased && phasedBackIn && replayMatchesWho g0 gLeft

/-! ### Me, the Immortal: counter retention across graveyard + replay determinism -/

#guard
  let g0 := addPermanent whoReplayMain meTheImmortal ⟨0⟩ ⟨0⟩
  let meObj := namedPermanent g0 "Me, the Immortal"
  let g1 := g0.addCounters meObj .plusOnePlusOne 3
  let g2 := g1.moveToOwnerGraveyard (g1.object! meObj.id) "dies"
  let meGy := namedGraveyardCard g2 ⟨0⟩ "Me, the Immortal"
  meGy.status.counterCount .plusOnePlusOne == 3 && replayMatchesWho g0 g2

/-! ### River Song: draw from bottom of library + replay determinism -/

#guard
  let g0 := clearLibWhoR (addPermanent whoReplayMain riverSong ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Put Mountain on bottom, then Forest on top
  let g0 := addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) forest ⟨0⟩
  let g1 := g0.draw ⟨0⟩ 1
  hasInHandWhoR g1 ⟨0⟩ "Mountain" && !hasInHandWhoR g1 ⟨0⟩ "Forest" && replayMatchesWho g0 g1

/-! ### Weeping Angel: combat damage prevention + shuffle into library + replay determinism -/

#guard
  let g0 := readyBfWhoR (addPermanent (addPermanent whoReplayMain weepingAngel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let angel := namedPermanent g0 "Weeping Angel"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 20
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[angel.id])
  let gBlk := skipToPending g1 .declareBlockers 20
  let g2 := mustApply gBlk ⟨1⟩ (.declareBlockers #[(bear.id, angel.id)])
  let gPost := skipTo g2 .postcombatMain 30
  -- Grizzly Bears was shuffled into P1's library instead of dying to first strike damage!
  !onBattlefield gPost "Grizzly Bears" &&
    !hasInGyWhoR gPost ⟨1⟩ "Grizzly Bears" &&
    onBattlefield gPost "Weeping Angel" &&
    replayMatchesWho g0 gPost

/-! ### Temple of Atropos: 3-player turn order reversal + replay determinism -/

#guard
  let g0 := whoReplay3p
  let g1 := g0.record (GameEvent.rules g0.turnNumber (.turn .turnOrderReversed) (.gameRule .staticAbility))
  let gEnd := skipTo g1 .end 40
  let gNext := skipTo (passAll3WhoR gEnd) .precombatMain 40
  -- After P0's turn ends with turnOrderReversed = true, active player wraps backward to P2!
  g1.turnOrderReversed && gNext.activePlayer == ⟨2⟩ && replayMatchesWho g0 gNext

end Mtg.Engine.Tests
