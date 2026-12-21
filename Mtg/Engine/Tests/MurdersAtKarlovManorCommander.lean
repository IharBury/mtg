import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Murders at Karlov Manor Commander (MKC) gameplay, replay determinism, and agent tests

Exercises *Murders at Karlov Manor Commander* (MKC) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Foreboding Steamboat**: APNAP `eachPlayerChooseExile` until-source-leaves + `Agent.choose` + replay.
- **Esix, Fractal Bloom**: CR 616.1 `replaceTokensWithChosenCreatureCopy` + `Agent.choose` + replay.
- **Enhanced Surveillance**: `OptionChoiceKind.extraSurveil` + `Agent.choose` + replay.
- **Stalking Leonin**: `OptionChoiceKind.secretChooseOpponent` + `Agent.choose` + replay.
- **Mob Verdict**: 3-player `OptionChoiceKind.secretCouncilVoteOtherPlayer` + `Agent.choose` + replay.
- **Prisoner's Dilemma**: 3-player `OptionChoiceKind.secretBinaryChoiceDamage` + `Agent.choose` + replay.
- **Agitator Ant**: APNAP `eachPlayerMayPutCounters` + goad + `Agent.choose` + replay.
- **Feather, Radiant Arbiter**: `copyForEachChosenTarget` + `Agent.choose` + replay.
- **Necromancy**: instant-speed flash cast + CR 514.3a cleanup sacrifice delayed trigger replay.
- **Eye of Duskmantle**: surveil-into-graveyard pay-life casting replay.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mkcReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mkcReplayThreeMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMkcR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentMkcR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsMkcR (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def clearLibMkcR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def pickReplMkcR (g : Game) (idx : Nat) : ReplacementId :=
  match g.pending with
  | .chooseReplacement _ cs => cs[idx]!
  | _ => panic! "expected chooseReplacement"

private def passThreeMkcR (g : Game) : Game :=
  mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def testInvestigateSorceryMkcR : CardDef :=
  fromOracle [
    "Examine Clue MKC Replay Test",
    "{U}",
    "Sorcery",
    "Investigate."
  ]

private def testSurveilOneSorceryMkcR : CardDef :=
  fromOracle [
    "Peek MKC Replay Test",
    "{U}",
    "Sorcery",
    "Surveil 1."
  ]

/-! ### Game.replayEvents & Agent.choose across Foreboding Steamboat -/

#guard
  let g0 := withBlackMana (addToHand
    (addPermanent (addPermanent (addPermanent
      (addPermanent (addPermanent (addPermanent (mkcReplayMain.addMana ⟨0⟩ .colorless 3)
        grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
      canyonMinotaur ⟨1⟩ ⟨1⟩) ragingGoblin ⟨1⟩ ⟨1⟩) centaurCourser ⟨1⟩ ⟨1⟩)
    forebodingSteamboat ⟨0⟩) ⟨0⟩ 2
  let boat := handCardNamed g0 ⟨0⟩ "Foreboding Steamboat"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast boat.id)) ⟨0⟩ .pay)
  let gEtb := passBoth gCast
  let agentOk0 := (Agent.choose gEtb ⟨0⟩).isSome
  let b0 := (namedPermanent gEtb "Grizzly Bears").id
  let h0 := (namedPermanent gEtb "Hill Giant").id
  let g1 := mustApply gEtb ⟨0⟩ (.choosePermanents #[b0, h0])
  let agentOk1 := (Agent.choose g1 ⟨1⟩).isSome
  let m1 := (namedPermanent g1 "Canyon Minotaur").id
  let r1 := (namedPermanent g1 "Raging Goblin").id
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.choosePermanents #[m1, r1])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk0 && agentOk1 &&
    !hasPermanentMkcR gRep ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentMkcR gRep ⟨0⟩ "Hill Giant" &&
    hasPermanentMkcR gRep ⟨0⟩ "Gray Ogre" &&
    !hasPermanentMkcR gRep ⟨1⟩ "Canyon Minotaur" &&
    !hasPermanentMkcR gRep ⟨1⟩ "Raging Goblin" &&
    hasPermanentMkcR gRep ⟨1⟩ "Centaur Courser"

/-! ### Game.replayEvents & Agent.choose across Esix, Fractal Bloom -/

#guard
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent mkcReplayMain
    esixFractalBloom ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) testInvestigateSorceryMkcR ⟨0⟩) ⟨0⟩ 1
  let sp := handCardNamed g0 ⟨0⟩ "Examine Clue MKC Replay Test"
  let gRepl := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let agentOk := (Agent.choose gRepl ⟨0⟩).isSome
  -- Choice 0 is decline, choice 1 is copy Hill Giant.
  let gDone := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement (pickReplMkcR gRepl 1))) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk && countPermanentsMkcR gRep ⟨0⟩ "Hill Giant" == 2 && countPermanentsMkcR gRep ⟨0⟩ "Clue" == 0

/-! ### Game.replayEvents & Agent.choose across Enhanced Surveillance -/

#guard
  let g0 := clearLibMkcR (withBlueMana (addToHand (addPermanent mkcReplayMain
    enhancedSurveillance ⟨0⟩ ⟨0⟩) testSurveilOneSorceryMkcR ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Peek MKC Replay Test"
  let gOpt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let agentOk := (Agent.choose gOpt ⟨0⟩).isSome
  let gSurv := mustApply gOpt ⟨0⟩ .accept
  let looked := gSurv.scryLookedIds ⟨0⟩ 3
  let gDone := Idle.settle (mustApply gSurv ⟨0⟩ (.surveil #[] looked)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk && looked.size == 3 && (gRep.objects.filter (·.zone == .graveyard ⟨0⟩)).size == 4

/-! ### Game.replayEvents & Agent.choose across Stalking Leonin -/

#guard
  let g0 := withWhiteMana (addToHand (mkcReplayThreeMain.addMana ⟨0⟩ .colorless 2)
    stalkingLeonin ⟨0⟩) ⟨0⟩ 1
  let cat := handCardNamed g0 ⟨0⟩ "Stalking Leonin"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cat.id)) ⟨0⟩ .pay
  let gEtb := passThreeMkcR (passThreeMkcR gCast)
  let agentOk := (Agent.choose gEtb ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gEtb ⟨0⟩ (.chooseMode 1)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let catRep := namedPermanent gRep "Stalking Leonin"
  agentOk && catRep.status.chosenPlayer == some ⟨2⟩ && catRep.status.secretChooser == some ⟨0⟩

/-! ### Game.replayEvents & Agent.choose across Mob Verdict (3-player Secret Council) -/

#guard
  let g0 := withRedMana (addToHand (addPermanent (mkcReplayThreeMain.addMana ⟨0⟩ .colorless 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) mobVerdict ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Mob Verdict"
  let gV0 := passThreeMkcR (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let agentOk0 := (Agent.choose gV0 ⟨0⟩).isSome
  -- P0 votes for P1 (idx 0 among [P1, P2])
  let gV1 := mustApply gV0 ⟨0⟩ (.chooseMode 0)
  let agentOk1 := (Agent.choose gV1 ⟨1⟩).isSome
  -- P1 votes for P0 (idx 0 among [P0, P2])
  let gV2 := mustApply gV1 ⟨1⟩ (.chooseMode 0)
  let agentOk2 := (Agent.choose gV2 ⟨2⟩).isSome
  -- P2 votes for P1 (idx 1 among [P0, P1])
  let gDone := Idle.settle (mustApply gV2 ⟨2⟩ (.chooseMode 1)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk0 && agentOk1 && agentOk2 &&
    (gRep.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    !hasPermanentMkcR gRep ⟨1⟩ "Grizzly Bears" &&
    (gRep.handObjects ⟨0⟩).size == 1

/-! ### Game.replayEvents & Agent.choose across Prisoner's Dilemma -/

#guard
  let g0 := withRedMana (addToHand (mkcReplayThreeMain.addMana ⟨0⟩ .colorless 3)
    prisonersDilemma ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Prisoner's Dilemma"
  let gC1 := passThreeMkcR (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let agentOk1 := (Agent.choose gC1 ⟨1⟩).isSome
  -- P1 chooses silence (mode 0), P2 chooses snitch (mode 1) => P1 takes 12, P2 takes 0
  let gC2 := mustApply gC1 ⟨1⟩ (.chooseMode 0)
  let agentOk2 := (Agent.choose gC2 ⟨2⟩).isSome
  let gDone := Idle.settle (mustApply gC2 ⟨2⟩ (.chooseMode 1)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk1 && agentOk2 &&
    (gRep.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 12 &&
    (gRep.player ⟨2⟩).life == (g0.player ⟨2⟩).life

/-! ### Game.replayEvents & Agent.choose across Agitator Ant -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent mkcReplayMain
    agitatorAnt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gEnd := skipTo g0 .end 40
  let gCh0 := passBoth gEnd
  let agentOk0 := (Agent.choose gCh0 ⟨0⟩).isSome
  let bear := namedPermanent gCh0 "Grizzly Bears"
  let gCh1 := mustApply gCh0 ⟨0⟩ (.choosePermanents #[bear.id])
  let agentOk1 := (Agent.choose gCh1 ⟨1⟩).isSome
  let giant := namedPermanent gCh1 "Hill Giant"
  let gDone := Idle.settle (mustApply gCh1 ⟨1⟩ (.choosePermanents #[giant.id])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bearRep := gRep.object! bear.id
  let giantRep := gRep.object! giant.id
  agentOk0 && agentOk1 &&
    bearRep.status.counterCount .plusOnePlusOne == 2 &&
    giantRep.status.counterCount .plusOnePlusOne == 2 &&
    !(gRep.effectiveGoadersOf giantRep).isEmpty

/-! ### Game.replayEvents & Agent.choose across Feather, Radiant Arbiter -/

#guard
  let g0 := withGreenMana (addToHand (addPermanent (addPermanent (mkcReplayMain.addMana ⟨0⟩ .colorless 2)
    featherRadiantArbiter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 1
  let feather := namedPermanent g0 "Feather, Radiant Arbiter"
  let bear := namedPermanent g0 "Grizzly Bears"
  let growth := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let gTrig := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ growth.id (.permanent feather.id)) ⟨0⟩ .pay)
  let agentOk := (Agent.choose gTrig ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    gRep.power (gRep.object! feather.id) == 7 &&
    gRep.power (gRep.object! bear.id) == 5

/-! ### Game.replayEvents across Necromancy instant-speed cleanup sacrifice -/

#guard
  let g0 := addToHand (addToGraveyard mkcReplayMain grizzlyBears ⟨0⟩) necromancy ⟨0⟩
  let gCom := withBlackMana ((skipTo g0 .beginningOfCombat 40).addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let bearGy := namedGraveyardCard gCom ⟨0⟩ "Grizzly Bears"
  let necro := handCardNamed gCom ⟨0⟩ "Necromancy"
  let gCast := passBoth (mustApply (mustApply gCom ⟨0⟩ (.cast necro.id)) ⟨0⟩ .pay)
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ (.target (.card bearGy.id))) 40
  let enteredOk := hasPermanentMkcR gRes ⟨0⟩ "Necromancy" && hasPermanentMkcR gRes ⟨0⟩ "Grizzly Bears"
  -- Advance past end step into next turn (passing through cleanup sacrifice trigger)
  let gNext := skipTo gRes .upkeep 60
  let gRep := gCom.replayEvents (gNext.events.extract gCom.events.size gNext.events.size)
  enteredOk && !hasPermanentMkcR gRep ⟨0⟩ "Necromancy" && !hasPermanentMkcR gRep ⟨0⟩ "Grizzly Bears"

/-! ### Game.replayEvents across Eye of Duskmantle surveil-cast -/

#guard
  let g0 := clearLibMkcR (withBlueMana (addToHand (addPermanent mkcReplayMain
    eyeOfDuskmantle ⟨0⟩ ⟨0⟩) testSurveilOneSorceryMkcR ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Peek MKC Replay Test"
  let gSurv := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let looked := gSurv.scryLookedIds ⟨0⟩ 1
  let gAfterSurv := Idle.settle (mustApply gSurv ⟨0⟩ (.surveil #[] looked)) 40
  let bearGy := namedGraveyardCard gAfterSurv ⟨0⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply gAfterSurv ⟨0⟩ (.cast bearGy.id)) ⟨0⟩ .pay) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermanentMkcR gRep ⟨0⟩ "Grizzly Bears" &&
    (gRep.player ⟨0⟩).life == (g0.player ⟨0⟩).life - 2

end Mtg.Engine.Tests
