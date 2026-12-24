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

private def hasSubstrWhoR (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def commandCardNamedWhoR? (g : Game) (nm : String) : Option GameObject :=
  (g.zoneObjects .command).find? fun o => (g.baseCard o).name == nm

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

private def addCommandPlanarWhoR (g : Game) (card : CardDef) (owner : PlayerId) (faceDown : Bool) : Game :=
  let (g1, obj) := g.allocObject card owner .command (controller := some owner)
  g1.change (.object obj.id (.faceDown faceDown))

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

/-! ### The Seventh Doctor (13467): interactive hand choice, defender guess, free cast / decline / right guess / land + replay -/

#guard
  let g0 := readyBfWhoR (addPermanent whoReplayMain theSeventhDoctor ⟨0⟩ ⟨0⟩)
  let g0 := addToHand (addToHand g0 testFourFourWhoR ⟨0⟩) mountain ⟨0⟩
  let doc := namedPermanent g0 "The Seventh Doctor"
  let golem := handCardNamed g0 ⟨0⟩ "Golem WHOR"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let gAtkStep := skipToPending g0 .declareAttackers 20
  let g1 := mustApply gAtkStep ⟨0⟩ (.declareAttackers #[doc.id])
  let gPickHand := passBoth g1
  -- Prompt 1: attacker chooses ANY card in hand (including lands!)
  let handPromptOk := match gPickHand.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨0⟩ && spec.candidates.contains golem.id && spec.candidates.contains mtn.id
    | _ => false
  let agPick := agentCanActWho gPickHand ⟨0⟩
  -- Branch A: P0 chooses Golem (MV 4 > 0 artifacts), P1 guesses "not greater" (mode 1 -> wrong!) -> P0 casts free
  let gGuessA := mustApply gPickHand ⟨0⟩ (.choosePermanents #[golem.id])
  let guessPromptOk := match gGuessA.pending with
    | .resolutionChoice p (.chooseOption (.seventhDoctorGuess ..)) => p == ⟨1⟩
    | _ => false
  let agGuess := agentCanActWho gGuessA ⟨1⟩
  let gOfferCast := mustApply gGuessA ⟨1⟩ (.chooseMode 1)
  let offerPromptOk := match gOfferCast.pending with
    | .resolutionChoice p (.castDuringResolution spec) =>
      p == ⟨0⟩ && spec.eligible == #[golem.id] && spec.withoutPaying
    | _ => false
  let gCastDone := Idle.settle (mustApply gOfferCast ⟨0⟩ .accept) 25
  let logDelta (g : Game) : Array String :=
    g.log.extract gPickHand.log.size g.log.size
  let logLeaksPrivate (g : Game) : Bool :=
    (logDelta g).any fun s =>
      hasSubstrWhoR s "guessed right" || hasSubstrWhoR s "guessed wrong" ||
        hasSubstrWhoR s "declines to cast" || hasSubstrWhoR s "Golem WHOR" ||
        hasSubstrWhoR s "Mountain"
  let branchAOk := onBattlefield gCastDone "Golem WHOR" && !onBattlefield gCastDone "Clue" &&
    (logDelta gCastDone).any (fun s => hasSubstrWhoR s "Golem WHOR") &&
    !(logDelta gCastDone).any (fun s => hasSubstrWhoR s "guessed right" || hasSubstrWhoR s "guessed wrong") &&
    replayMatchesWho g0 gCastDone
  -- Branch B: Same wrong guess, but P0 declines to cast -> investigates instead (Clue token, Golem stays in hand, private log!)
  let gDeclineDone := Idle.settle (mustApply gOfferCast ⟨0⟩ .decline) 25
  let branchBOk := !onBattlefield gDeclineDone "Golem WHOR" && hasInHandWhoR gDeclineDone ⟨0⟩ "Golem WHOR" &&
    onBattlefield gDeclineDone "Clue" && !logLeaksPrivate gDeclineDone &&
    replayMatchesWho g0 gDeclineDone
  -- Branch C: P1 guesses "greater" (mode 0 -> right!) -> no cast prompt, P0 investigates immediately (private log!)
  let gRightDone := Idle.settle (mustApply gGuessA ⟨1⟩ (.chooseMode 0)) 25
  let branchCOk := !onBattlefield gRightDone "Golem WHOR" && hasInHandWhoR gRightDone ⟨0⟩ "Golem WHOR" &&
    onBattlefield gRightDone "Clue" && !logLeaksPrivate gRightDone &&
    replayMatchesWho g0 gRightDone
  -- Branch D: P0 chooses Mountain (MV 0, land), P1 guesses "greater" (mode 0 -> wrong, but land can't be cast -> investigates, private log!)
  let gGuessLand := mustApply gPickHand ⟨0⟩ (.choosePermanents #[mtn.id])
  let gLandDone := Idle.settle (mustApply gGuessLand ⟨1⟩ (.chooseMode 0)) 25
  let branchDOk := hasInHandWhoR gLandDone ⟨0⟩ "Mountain" && onBattlefield gLandDone "Clue" &&
    !logLeaksPrivate gLandDone && replayMatchesWho g0 gLandDone
  -- Branch E: empty hand investigates immediately
  let gE0 := readyBfWhoR (addPermanent whoReplayMain theSeventhDoctor ⟨0⟩ ⟨0⟩)
  let docE := namedPermanent gE0 "The Seventh Doctor"
  let gEDone := Idle.settle (passBoth (mustApply (skipToPending gE0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[docE.id]))) 25
  handPromptOk && agPick && guessPromptOk && agGuess && offerPromptOk &&
    branchAOk && branchBOk && branchCOk && branchDOk &&
    onBattlefield gEDone "Clue" && replayMatchesWho gE0 gEDone

/-! ### The Toymaker's Trap (13468): interactive secret number, opponent guess, guessed-number life loss, right-guess sacrifice -/

#guard
  let g0 := addPermanent whoReplayMain theToymakersTrap ⟨0⟩ ⟨0⟩
  let gEnd0 := skipTo g0 .end 40
  let gEnd1 := skipTo (passBoth gEnd0) .end 40
  let gUpk := skipTo (passBoth gEnd1) .upkeep 40
  let p1LifeBefore := (gUpk.player ⟨1⟩).life
  let p0HandBefore := (gUpk.player ⟨0⟩).hand.size
  -- Pass priority so upkeep trigger resolves and prompts P0 to secretly choose 1..5
  let gChooseNum := passBoth gUpk
  let numPromptOk := match gChooseNum.pending with
    | .resolutionChoice p (.chooseOption (.toymakerChooseNumber _ avail _ _)) =>
      p == ⟨0⟩ && avail == #[1, 2, 3, 4, 5]
    | _ => false
  let agNum := agentCanActWho gChooseNum ⟨0⟩
  -- P0 secretly chooses 4 (mode 3 in [1,2,3,4,5]) -> prompts P1 to guess 1..5
  let gOppGuess := mustApply gChooseNum ⟨0⟩ (.chooseMode 3)
  let oppPromptOk := match gOppGuess.pending with
    | .resolutionChoice p (.chooseOption (.toymakerOppGuess _ _ 4 _)) => p == ⟨1⟩
    | _ => false
  let agOpp := agentCanActWho gOppGuess ⟨1⟩
  -- Branch A (wrong guess): P1 guesses 2 (mode 1) -> P1 loses 2 life (GUESSED number, not 4!), P0 draws 1, Trap stays
  let gWrong := Idle.settle (mustApply gOppGuess ⟨1⟩ (.chooseMode 1)) 20
  let trapAfterWrong := namedPermanent gWrong "The Toymaker's Trap"
  let wrongOk := trapAfterWrong.status.chosenNames.contains "4" &&
    (gWrong.player ⟨1⟩).life == p1LifeBefore - 2 &&
    (gWrong.player ⟨0⟩).hand.size == p0HandBefore + 1 &&
    replayMatchesWho g0 gWrong
  -- Branch B (right guess): P1 guesses 4 (mode 3) -> P1 loses 0 life, P0 draws 0, Trap is sacrificed!
  let gRight := Idle.settle (mustApply gOppGuess ⟨1⟩ (.chooseMode 3)) 20
  let rightOk := !onBattlefield gRight "The Toymaker's Trap" &&
    hasInGyWhoR gRight ⟨0⟩ "The Toymaker's Trap" &&
    (gRight.player ⟨1⟩).life == p1LifeBefore &&
    (gRight.player ⟨0⟩).hand.size == p0HandBefore &&
    replayMatchesWho g0 gRight
  numPromptOk && agNum && oppPromptOk && agOpp && wrongOk && rightOk

/-! ### The Valeyard + Truth or Consequences: optional extra vote (accept vs. decline, CR 701.38c–d) -/

#guard
  let g0 := addPermanent whoReplayMain theValeyard ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withRedMana (addToHand g0 truthOrConsequences ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let toc := handCardNamed g0 ⟨0⟩ "Truth or Consequences"
  let p0Hand0 := (g0.player ⟨0⟩).hand.size - 1
  let p1Life0 := (g0.player ⟨1⟩).life
  let gVote1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast toc.id)) ⟨0⟩ .pay)
  -- P0 casts mandatory vote: truth (mode 0)
  let gOptExtra := mustApply gVote1 ⟨0⟩ (.chooseMode 0)
  -- P0 is now prompted for The Valeyard's OPTIONAL additional vote (accept mode 0/1 or decline!)
  let optPromptOk := match gOptExtra.pending with
    | .resolutionChoice p (.chooseOption (.mode _ avail _)) => p == ⟨0⟩ && avail == #[0, 1, 2]
    | _ => false
  let agOpt := agentCanActWho gOptExtra ⟨0⟩
  -- Branch A: P0 accepts optional extra vote for truth (mode 0), P1 votes consequences (mode 1) -> P0 draws 2, P1 takes 3
  let gP1A := mustApply gOptExtra ⟨0⟩ (.chooseMode 0)
  let gAcceptDone := Idle.settle (mustApply gP1A ⟨1⟩ (.chooseMode 1)) 20
  let acceptOk := (gAcceptDone.player ⟨0⟩).hand.size == p0Hand0 + 2 &&
    (gAcceptDone.player ⟨1⟩).life == p1Life0 - 3 &&
    replayMatchesWho g0 gAcceptDone
  -- Branch B: P0 declines optional extra vote (.decline), P1 votes consequences (mode 1) -> P0 draws 1, P1 takes 3
  let gP1B := mustApply gOptExtra ⟨0⟩ .decline
  let gDeclineDone := Idle.settle (mustApply gP1B ⟨1⟩ (.chooseMode 1)) 20
  let declineOk := (gDeclineDone.player ⟨0⟩).hand.size == p0Hand0 + 1 &&
    (gDeclineDone.player ⟨1⟩).life == p1Life0 - 3 &&
    replayMatchesWho g0 gDeclineDone
  optPromptOk && agOpt && acceptOk && declineOk

/-! ### Day of the Moon: interactive creature card name choice per chapter + cumulative goading -/

#guard
  let g0 := addPermanent (addPermanent whoReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) testFourFourWhoR ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 dayOfTheMoon ⟨0⟩) ⟨0⟩ 3
  let bear := namedPermanent g0 "Grizzly Bears"
  let golem := namedPermanent g0 "Golem WHOR"
  let dotm := handCardNamed g0 ⟨0⟩ "Day of the Moon"
  -- Cast Day of the Moon -> enters with 1 lore counter -> Chapter I triggers and prompts for a creature card name!
  let gCh1Prompt := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dotm.id)) ⟨0⟩ .pay))
  let ch1PromptOk := match gCh1Prompt.pending with
    | .resolutionChoice p (.chooseOption (.cardName _ _ false true true false)) => p == ⟨0⟩
    | _ => false
  -- Chapter I: P0 explicitly chooses "Grizzly Bears" (goads Grizzly Bears only, NOT Golem WHOR)
  let gCh1Done := Idle.settle (mustApply gCh1Prompt ⟨0⟩ (.chooseName "Grizzly Bears")) 20
  let ch1Ok := (gCh1Done.object! bear.id).status.goaded && !(gCh1Done.object! golem.id).status.goaded
  -- Advance to P1's combat: Grizzly Bears is goaded so P1 MUST attack with it!
  let gEnd0 := skipTo gCh1Done .end 40
  let gP1Atk := skipToPending (passBoth gEnd0) .declareAttackers 40
  let noAtkRejected := !(gP1Atk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let gP1DidAtk := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[bear.id])
  let gEnd1 := skipTo gP1DidAtk .end 40
  let gMain2 := skipTo (passBoth gEnd1) .precombatMain 40
  let gCh2Prompt := passBoth gMain2
  let ch2PromptOk := match gCh2Prompt.pending with
    | .resolutionChoice p (.chooseOption (.cardName _ _ false true true false)) => p == ⟨0⟩
    | _ => false
  -- Chapter II: P0 chooses "Golem WHOR" -> BOTH Grizzly Bears (from Ch I) AND Golem WHOR (from Ch II) are goaded!
  let gCh2Done := Idle.settle (mustApply gCh2Prompt ⟨0⟩ (.chooseName "Golem WHOR")) 20
  let ch2Ok := (gCh2Done.object! bear.id).status.goaded && (gCh2Done.object! golem.id).status.goaded &&
    (namedPermanent gCh2Done "Day of the Moon").status.chosenNames.size == 2 &&
    replayMatchesWho g0 gCh2Done
  ch1PromptOk && ch1Ok && noAtkRejected && ch2PromptOk && ch2Ok

/-! ### Planechase: real planeswalking (Start the TARDIS), Two Streams Facility, Caught in a Parallel Universe, Human–Time Lord Meta-Crisis -/

#guard
  -- 1. Two Streams Facility interactive choice ("red waterfall" vs "green anchor") + chaos swap
  let gTS0 := addPermanent (addCommandPlanarWhoR whoReplayMain twoStreamsFacility ⟨0⟩ true) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearTS := namedPermanent gTS0 "Grizzly Bears"
  let (gTS1, toId?) := gTS0.planeswalk ⟨0⟩
  let gTSPrompt := passBoth (gTS1.receivePriority gTS1.activePlayer)
  let tsPromptOk := match gTSPrompt.pending with
    | .resolutionChoice p (.chooseOption (.chooseNamedAnchor ..)) => p == ⟨0⟩
    | _ => false
  -- P0 chooses "red waterfall" (mode 1 -> creatures get +2/+0 and haste), P1 chooses "green anchor" (mode 0)
  let gTSAfterP0 := mustApply gTSPrompt ⟨0⟩ (.chooseMode 1)
  let gTSDone := Idle.settle (mustApply gTSAfterP0 ⟨1⟩ (.chooseMode 0)) 20
  let tsChoicesOk := (gTSDone.player ⟨0⟩).lastChosenAnchor == some "red waterfall" &&
    (gTSDone.player ⟨1⟩).lastChosenAnchor == some "green anchor" &&
    gTSDone.power (gTSDone.object! bearTS.id) == 4 &&
    gTSDone.landPlaysAllowed ⟨1⟩ == 2
  -- Chaos ensues via rollPlanarDie outcome 2 -> swaps P0 to "green anchor" and P1 to "red waterfall"
  let gTSChaos0 := gTSDone.rollPlanarDie ⟨0⟩ 2
  let gTSChaos := Idle.settle (gTSChaos0.receivePriority gTSChaos0.activePlayer) 20
  let tsSwapOk := (gTSChaos.player ⟨0⟩).lastChosenAnchor == some "green anchor" &&
    (gTSChaos.player ⟨1⟩).lastChosenAnchor == some "red waterfall" &&
    gTSChaos.power (gTSChaos.object! bearTS.id) == 2 &&
    gTSChaos.landPlaysAllowed ⟨0⟩ == 2 &&
    gTSChaos.landPlaysAllowed ⟨1⟩ == 1

  -- 2. Start the TARDIS planeswalks from Two Streams Facility to Caught in a Parallel Universe (interactive left-creature choice!)
  --    After Caught in a Parallel Universe's encounter trigger resolves, CR 704.6f automatically planeswalks away to Ood Sphere!
  let gCP0 := addCommandPlanarWhoR
    (addCommandPlanarWhoR (addCommandPlanarWhoR whoReplayMain twoStreamsFacility ⟨0⟩ false)
      caughtInAParallelUniverse ⟨0⟩ true)
    oodSphere ⟨0⟩ true
  let gCP0 := addPermanent (addPermanent (addPermanent gCP0 grizzlyBears ⟨1⟩ ⟨1⟩) testFourFourWhoR ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gCP0 := withBlueMana (addToHand gCP0 startTheTardis ⟨0⟩) ⟨0⟩ 2
  let bearP1 := (gCP0.permanentsOf ⟨1⟩).find? (fun o => gCP0.name o == "Grizzly Bears") |>.get!
  let bearP0 := (gCP0.permanentsOf ⟨0⟩).find? (fun o => gCP0.name o == "Grizzly Bears") |>.get!
  let stt := handCardNamed gCP0 ⟨0⟩ "Start the TARDIS"
  -- Cast Start the TARDIS -> Surveil 2 (put all on top), draw, accept "may planeswalk"
  let gCP1 := passBoth (mustApply (mustApply gCP0 ⟨0⟩ (.cast stt.id)) ⟨0⟩ .pay)
  let gCP2 := match gCP1.pending with
    | .surveil p n _ => mustApply gCP1 p (.surveil (gCP1.scryLookedIds p n) #[])
    | _ => gCP1
  let gCP3 := mustApply gCP2 ⟨0⟩ .accept -- accept "You may planeswalk"
  let gCPPrompt := passBoth gCP3 -- Caught in a Parallel Universe encounter trigger resolves!
  let cpActiveWhileResolving :=
    (commandCardNamedWhoR? gCPPrompt "Caught in a Parallel Universe").any fun o =>
      !o.status.faceDown && Game.isCommandActiveCard o (gCPPrompt.baseCard o)
  let cpPromptOk := match gCPPrompt.pending with
    | .resolutionChoice p (.chooseObjects spec) => p == ⟨0⟩ && spec.candidates.size == 2
    | _ => false
  -- P0 chooses P1's LOWER-power creature (Grizzly Bears, NOT Golem WHOR!)
  let gCPAfterP0 := mustApply gCPPrompt ⟨0⟩ (.choosePermanents #[bearP1.id])
  let gCPDone := Idle.settle (mustApply gCPAfterP0 ⟨1⟩ (.choosePermanents #[bearP0.id])) 20
  let p0CopiedBear := (gCPDone.permanentsOf ⟨0⟩).any fun o =>
    o.printed.isToken && gCPDone.name o == "Grizzly Bears" && gCPDone.hasSimpleKeyword o .menace
  let p0DidNotCopyGolem := !(gCPDone.permanentsOf ⟨0⟩).any fun o => gCPDone.name o == "Golem WHOR"
  -- CR 704.6f / 312.7: Caught in a Parallel Universe is turned face down and Ood Sphere turns face up!
  let cpDepartedOk :=
    (commandCardNamedWhoR? gCPDone "Caught in a Parallel Universe").any (fun o =>
      o.status.faceDown && !Game.isCommandActiveCard o (gCPDone.baseCard o)) &&
    (commandCardNamedWhoR? gCPDone "Ood Sphere").any (fun o =>
      !o.status.faceDown && Game.isCommandActiveCard o (gCPDone.baseCard o)) &&
    (commandCardNamedWhoR? gCPDone "Two Streams Facility").any (·.status.faceDown)

  -- 3. Human–Time Lord Meta-Crisis: interactive 1-or-2 creature choice + CR 704.6f departure to Singing Towers of Darillium
  let gMC0 := addCommandPlanarWhoR
    (addCommandPlanarWhoR whoReplayMain humanTimeLordMetaCrisis ⟨0⟩ true)
    singingTowersOfDarillium ⟨0⟩ true
  let gMC0 := addPermanent (addPermanent gMC0 grizzlyBears ⟨0⟩ ⟨0⟩) testFourFourWhoR ⟨0⟩ ⟨0⟩
  let mcBear := namedPermanent gMC0 "Grizzly Bears"
  let mcGolem := namedPermanent gMC0 "Golem WHOR"
  let (gMC1, _) := gMC0.planeswalk ⟨0⟩
  let gMCFirst := passBoth (gMC1.receivePriority gMC1.activePlayer)
  -- P0 chooses Grizzly Bears (2/2) as FIRST creature (not the 4/4 Golem!)
  let gMCSecond := mustApply gMCFirst ⟨0⟩ (.choosePermanents #[mcBear.id])
  -- Branch A: P0 chooses Golem (power 4) as SECOND creature -> Grizzly Bears token with 4 +1/+1 counters (6/6)!
  let gMCWith2 := Idle.settle (mustApply gMCSecond ⟨0⟩ (.choosePermanents #[mcGolem.id])) 20
  let mc2Ok := (gMCWith2.permanentsOf ⟨0⟩).any (fun o =>
      o.printed.isToken && gMCWith2.name o == "Grizzly Bears" &&
        o.status.counterCount .plusOnePlusOne == 4 && gMCWith2.power o == 6) &&
    (commandCardNamedWhoR? gMCWith2 "Human–Time Lord Meta-Crisis").any (·.status.faceDown) &&
    (commandCardNamedWhoR? gMCWith2 "Singing Towers of Darillium").any (!·.status.faceDown)
  -- Branch B: P0 declines second creature -> Grizzly Bears token with 0 +1/+1 counters (2/2)!
  let gMCWith1 := Idle.settle (mustApply gMCSecond ⟨0⟩ .decline) 20
  let mc1Ok := (gMCWith1.permanentsOf ⟨0⟩).any (fun o =>
      o.printed.isToken && gMCWith1.name o == "Grizzly Bears" &&
        o.status.counterCount .plusOnePlusOne == 0 && gMCWith1.power o == 2) &&
    (commandCardNamedWhoR? gMCWith1 "Human–Time Lord Meta-Crisis").any (·.status.faceDown) &&
    (commandCardNamedWhoR? gMCWith1 "Singing Towers of Darillium").any (!·.status.faceDown)

  toId?.isSome && tsPromptOk && tsChoicesOk && tsSwapOk && replayMatchesWho gTS0 gTSChaos &&
    cpActiveWhileResolving && cpPromptOk && p0CopiedBear && p0DidNotCopyGolem && cpDepartedOk &&
    replayMatchesWho gCP0 gCPDone &&
    mc2Ok && mc1Ok && replayMatchesWho gMC0 gMCWith2 && replayMatchesWho gMC0 gMCWith1

/-! ### Susan Foreman (`.planeswalkLookTopTwo`): look at top 2 planar cards, top-or-bottom choice, spell/die/CR 704.6f + replay -/

#guard
  -- Setup: Two Streams Facility (face up), planar deck = [Antarctic Research Base, Ood Sphere, Singing Towers of Darillium]
  let g0 := addPermanent whoReplayMain susanForeman ⟨0⟩ ⟨0⟩
  let g0 := addCommandPlanarWhoR g0 twoStreamsFacility ⟨0⟩ false
  let g0 := addCommandPlanarWhoR g0 antarcticResearchBase ⟨0⟩ true
  let g0 := addCommandPlanarWhoR g0 oodSphere ⟨0⟩ true
  let g0 := addCommandPlanarWhoR g0 singingTowersOfDarillium ⟨0⟩ true
  let g0 := withBlueMana (addToHand g0 startTheTardis ⟨0⟩) ⟨0⟩ 2
  let arbId := (commandCardNamedWhoR? g0 "Antarctic Research Base").get!.id
  let oodId := (commandCardNamedWhoR? g0 "Ood Sphere").get!.id
  let stId := (commandCardNamedWhoR? g0 "Singing Towers of Darillium").get!.id
  let stt := handCardNamed g0 ⟨0⟩ "Start the TARDIS"
  -- 1) Cast Start the TARDIS -> Surveil 2, draw, accept "You may planeswalk" -> Susan Foreman prompts!
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast stt.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .surveil p n _ => mustApply g1 p (.surveil (g1.scryLookedIds p n) #[])
    | _ => g1
  let gSusan1 := mustApply g2 ⟨0⟩ .accept
  let susan1PromptOk := match gSusan1.pending with
    | .resolutionChoice p (.chooseOption (.susanPlaneswalkOrder t0 t1 ..)) =>
      p == ⟨0⟩ && t0 == arbId && t1 == oodId
    | _ => false
  let agSusan1 := agentCanActWho gSusan1 ⟨0⟩
  -- Choose mode 1: put Ood Sphere on top, put Antarctic Research Base on the BOTTOM of the planar deck!
  let gAfter1 := Idle.settle (mustApply gSusan1 ⟨0⟩ (.chooseMode 1)) 20
  let after1Ok :=
    (commandCardNamedWhoR? gAfter1 "Ood Sphere").any (!·.status.faceDown) &&
    (commandCardNamedWhoR? gAfter1 "Two Streams Facility").any (·.status.faceDown) &&
    (commandCardNamedWhoR? gAfter1 "Antarctic Research Base").any (·.status.faceDown) &&
    replayMatchesWho g0 gAfter1
  -- 2) Roll planar die outcome 1 (planeswalk): remaining deck order MUST be [Singing Towers, Antarctic Research Base, Two Streams]!
  let gSusan2 := gAfter1.rollPlanarDie ⟨0⟩ 1
  let susan2PromptOk := match gSusan2.pending with
    | .resolutionChoice p (.chooseOption (.susanPlaneswalkOrder t0 t1 ..)) =>
      p == ⟨0⟩ && t0 == stId && t1 == arbId
    | _ => false
  -- Choose mode 0: keep Singing Towers on top, put Antarctic Research Base on bottom again -> Singing Towers turns face up!
  let gAfter2 := Idle.settle (mustApply gSusan2 ⟨0⟩ (.chooseMode 0)) 20
  let after2Ok :=
    (commandCardNamedWhoR? gAfter2 "Singing Towers of Darillium").any (!·.status.faceDown) &&
    (commandCardNamedWhoR? gAfter2 "Ood Sphere").any (·.status.faceDown) &&
    replayMatchesWho g0 gAfter2
  -- 3) Susan Foreman composes with CR 704.6f post-encounter phenomenon departure!
  let gP0 := addPermanent (addPermanent whoReplayMain susanForeman ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gP0 := addCommandPlanarWhoR gP0 humanTimeLordMetaCrisis ⟨0⟩ true
  let gP0 := addCommandPlanarWhoR gP0 oodSphere ⟨0⟩ true
  let gP0 := addCommandPlanarWhoR gP0 singingTowersOfDarillium ⟨0⟩ true
  let pOodId := (commandCardNamedWhoR? gP0 "Ood Sphere").get!.id
  let pStId := (commandCardNamedWhoR? gP0 "Singing Towers of Darillium").get!.id
  let pBear := namedPermanent gP0 "Grizzly Bears"
  let (gP1, _) := gP0.planeswalk ⟨0⟩ -- Susan looks at [Meta-Crisis, Ood Sphere]
  let gP2 := mustApply gP1 ⟨0⟩ (.chooseMode 0) -- Keep Meta-Crisis on top, put Ood Sphere on bottom -> encounters Meta-Crisis!
  let gP3 := passBoth (gP2.receivePriority gP2.activePlayer) -- Encounter trigger resolves -> prompts for first creature
  let gP3b := mustApply gP3 ⟨0⟩ (.choosePermanents #[pBear.id]) -- Choose Grizzly Bears first
  let gP4 := mustApply gP3b ⟨0⟩ .decline -- Decline second creature (Susan Foreman) -> finishes trigger!
  -- Encounter trigger finishes -> CR 704.6f planeswalks away -> Susan Foreman looks at [Singing Towers, Ood Sphere]!
  let susanSbaPromptOk := match gP4.pending with
    | .resolutionChoice p (.chooseOption (.susanPlaneswalkOrder t0 t1 ..)) =>
      p == ⟨0⟩ && t0 == pStId && t1 == pOodId
    | _ => false
  -- Choose mode 1: put Ood Sphere on top -> Meta-Crisis leaves face-up slot and Ood Sphere turns face up!
  let gPDone := Idle.settle (mustApply gP4 ⟨0⟩ (.chooseMode 1)) 20
  let sbaComposeOk :=
    (commandCardNamedWhoR? gPDone "Human–Time Lord Meta-Crisis").any (·.status.faceDown) &&
    (commandCardNamedWhoR? gPDone "Ood Sphere").any (!·.status.faceDown) &&
    replayMatchesWho gP0 gPDone
  susan1PromptOk && agSusan1 && after1Ok && susan2PromptOk && after2Ok &&
    susanSbaPromptOk && sbaComposeOk

/-! ### The Doctor's Childhood Barn: chaos untap + phase out + `.whileFaceUp` `.cantPhaseIn` + planeswalk (incl. phenomenon) phase-in + replay -/

#guard
  let g0 := addPermanent whoReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := setTapped g0 bear.id true
  let g0 := addCommandPlanarWhoR g0 theDoctorsChildhoodBarn ⟨0⟩ false
  let g0 := addCommandPlanarWhoR g0 fixedPointInTime ⟨0⟩ true
  let g0 := addCommandPlanarWhoR g0 oodSphere ⟨0⟩ true
  let barnId := (commandCardNamedWhoR? g0 "The Doctor's Childhood Barn").get!.id
  -- 1) Roll chaos (outcome 2) -> Barn chaos trigger prompts P0 for target nonland permanent P1 controls
  let gC0 := g0.rollPlanarDie ⟨0⟩ 2
  let gC1 := gC0.receivePriority gC0.activePlayer
  let gC2 := match gC1.pending with
    | .chooseTargets p => mustApply gC1 p (.target (.permanent bear.id))
    | _ => gC1
  let gAfterChaos := Idle.settle gC2 20
  let bearAfterChaos := gAfterChaos.object! bear.id
  let chaosOk :=
    !bearAfterChaos.status.tapped &&
    bearAfterChaos.status.phasedOut &&
    gAfterChaos.cantPhaseIn bearAfterChaos &&
    gAfterChaos.activeEffects.any (fun (_, s) =>
      match s with
      | .gameRule (.cantPhaseIn oid) (.whileFaceUp srcId) => oid == bear.id && srcId == barnId
      | _ => false)
  -- 2) Advance to P1's precombat main phase (past P1's untap step): Bear MUST remain phased out!
  let gEnd0 := skipTo gAfterChaos .end 40
  let gP1Main := skipTo (passBoth gEnd0) .precombatMain 40
  let bearStillPhased := (gP1Main.object! bear.id).status.phasedOut &&
    gP1Main.cantPhaseIn (gP1Main.object! bear.id)
  -- 3) Planeswalk onto the PHENOMENON Fixed Point in Time:
  --    - Barn turns face down -> cantPhaseIn immediately ends!
  --    - Encountering a phenomenon emits planeswalked (CR 901.11) -> Barn's delayed trigger fires IMMEDIATELY!
  let (gPw0, _) := gP1Main.planeswalk ⟨1⟩
  let barnFaceDownNow := (commandCardNamedWhoR? gPw0 "The Doctor's Childhood Barn").any (·.status.faceDown)
  let lockClearedNow := !gPw0.cantPhaseIn (gPw0.object! bear.id)
  let delayedQueuedOnPhenom := gPw0.waitingTriggers.any fun wt =>
    wt.delayedTrigger.isSome && wt.source.id == barnId
  -- 4) Resolve both Fixed Point in Time's encounter trigger AND Barn's delayed phase-in trigger!
  let gDone := Idle.settle (gPw0.receivePriority gPw0.activePlayer) 30
  let bearPhasedIn := !(gDone.object! bear.id).status.phasedOut && (gDone.object! bear.id).isOnBattlefield
  let phenDepartedToOod :=
    (commandCardNamedWhoR? gDone "Fixed Point in Time").any (·.status.faceDown) &&
    (commandCardNamedWhoR? gDone "Ood Sphere").any (!·.status.faceDown)
  chaosOk && bearStillPhased && barnFaceDownNow && lockClearedNow &&
    delayedQueuedOnPhenom && bearPhasedIn && phenDepartedToOod &&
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
