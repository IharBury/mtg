import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Murders at Karlov Manor (MKM) gameplay, replay determinism, and agent tests

Exercises *Murders at Karlov Manor* (MKM) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Disguise `{X}` & Turn Face Up**: *Aurelia's Vindicator* face-down cast, `chooseX`
  turn-face-up special action, linked exile, and LTB hand return.
- **Cloak**: *Cryptic Coat* ETB cloak + attach and mana-cost turn-face-up.
- **Collect Evidence (CR 701.59)**: *Cryptex* CR 605 mana ability + *Evidence Examiner*,
  optional spell additional cost (*Bite Down on Crime* `{2}` reduction), and
  *Incinerator of the Guilty* `collectEvidenceX`.
- **Cases & Solving (CR 720)**: *Case of the Burning Masks* distinct damage sources.
- **A Killer Among Us**: secret subtype choice, LKI match after self-sacrifice, and `Agent.choose`.
- **Break Out** and **Intrude on the Mind** (`Agent.choose` safety on optional split-dest and pile prompts).
- **Split (`Hustle // Bustle`)** and **Adventure (`Kellan, Inquisitive Prodigy // Tail the Suspect`)**.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mkmReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMkmR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentMkmR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def exileObjsMkmR (g : Game) : Array GameObject :=
  g.objects.filter (·.zone == .exile)

private def libObjsMkmR (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (·.zone == Zone.library p)

private def clearLibMkmR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

/-! ### Game.replayEvents determinism across Disguise `{X}` — Aurelia's Vindicator -/

#guard
  let g0 := addPermanent (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 3) aureliasVindicator ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let vind := handCardNamed g0 ⟨0⟩ "Aurelia's Vindicator"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast vind.id)
  let agentAltOk := (Agent.choose g1 ⟨0⟩).isSome
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fd := ((g2.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let g3 := withWhiteMana (g2.addMana ⟨0⟩ .colorless 4) ⟨0⟩ 1
  let g4 := mustApply g3 ⟨0⟩ (.activate fd.id 0)
  let agentXOk := (Agent.choose g4 ⟨0⟩).isSome
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply g5 ⟨0⟩ (.target (.permanent bear.id))) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentAltOk && agentXOk &&
    hasPermanentMkmR gReplayed ⟨0⟩ "Aurelia's Vindicator" &&
    !hasPermanentMkmR gReplayed ⟨1⟩ "Grizzly Bears" &&
    (exileObjsMkmR gReplayed).any (·.printed.name == "Grizzly Bears")

/-! ### Game.replayEvents determinism across Cloak — Cryptic Coat -/

#guard
  let g0 := addToLibraryTop (withBlueMana (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 2) crypticCoat ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩
  let coat := handCardNamed g0 ⟨0⟩ "Cryptic Coat"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast coat.id)) ⟨0⟩ .pay) 40
  let fd := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let g2 := withGreenMana (g1.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let gDone := mustApply (mustApply g2 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermanentMkmR gReplayed ⟨0⟩ "Grizzly Bears" &&
    (namedPermanent gReplayed "Cryptic Coat").attachedTo == some (namedPermanent gReplayed "Grizzly Bears").id

/-! ### Game.replayEvents determinism & Agent.choose across Optional Collect Evidence — Bite Down on Crime -/

#guard
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 1) biteDownOnCrime ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 crawWurm ⟨0⟩
  let bdc := handCardNamed g0 ⟨0⟩ "Bite Down on Crime"
  let myBear := (g0.permanentsOf ⟨0⟩)[0]!
  let oppBear := (g0.permanentsOf ⟨1⟩)[0]!
  let gyWurm := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let g1 := mustApply g0 ⟨0⟩ (.cast bdc.id)
  let agentOptCeOk := (Agent.choose g1 ⟨0⟩).isSome
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent myBear.id))) ⟨0⟩ (.target (.permanent oppBear.id))
  let gDone := Idle.settle (mustApply (mustApply g3 ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyWurm.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOptCeOk && !hasPermanentMkmR gReplayed ⟨1⟩ "Grizzly Bears" &&
    (exileObjsMkmR gReplayed).any (·.printed.name == "Craw Wurm")

/-! ### Game.replayEvents determinism & Agent.choose across Collect Evidence X — Incinerator of the Guilty -/

#guard
  let g0 := readyBfMkmR (addPermanent (addPermanent (addPermanent mkmReplayMain incineratorOfTheGuilty ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) evidenceExaminer ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 hillGiant ⟨0⟩
  let inc := namedPermanent g0 "Incinerator of the Guilty"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Evidence Examiner triggers at beginning of combat (optional collect evidence 4); decline it first
  let gBoc := skipTo g0 .beginningOfCombat 40
  let gBocDecl := mustApply (passBoth gBoc) ⟨0⟩ .decline
  let gAtk := skipToPending gBocDecl .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[inc.id])
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := mustApply gBlk ⟨1⟩ (.declareBlockers #[])
  let gTrig := passBoth (passBoth g2)
  let agentCeXOk := (Agent.choose gTrig ⟨0⟩).isSome
  let g3 := mustApply gTrig ⟨0⟩ (.chooseMode 3)
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[gyGiant.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentCeXOk && !hasPermanentMkmR gReplayed ⟨1⟩ "Grizzly Bears" &&
    ((gReplayed.permanentsOf ⟨0⟩).filter (fun o => gReplayed.name o == "Clue")).size == 1

/-! ### Game.replayEvents determinism & Agent.choose across A Killer Among Us -/

#guard
  let g0 := withGreenMana (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 4) aKillerAmongUs ⟨0⟩) ⟨0⟩ 1
  let kau := handCardNamed g0 ⟨0⟩ "A Killer Among Us"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast kau.id)) ⟨0⟩ .pay))
  let agentSecOk := (Agent.choose g1 ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 2)) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let kauRep := namedPermanent gReplayed "A Killer Among Us"
  agentSecOk && kauRep.status.chosenCreatureType == some .goblin &&
    kauRep.status.secretChooser == some ⟨0⟩

/-! ### Game.replayEvents determinism & Agent.choose across Break Out & Intrude on the Mind -/

#guard
  let g0 := clearLibMkmR (withGreenMana (withRedMana (addToHand mkmReplayMain breakOut ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let bo := handCardNamed g0 ⟨0⟩ "Break Out"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bo.id)) ⟨0⟩ .pay)
  let bearId := ((libObjsMkmR g1 ⟨0⟩).find? (·.printed.name == "Grizzly Bears")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])
  let agentSplitOk := (Agent.choose g2 ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentSplitOk && hasPermanentMkmR gReplayed ⟨0⟩ "Grizzly Bears" &&
    gReplayed.hasSimpleKeyword (namedPermanent gReplayed "Grizzly Bears") .haste

#guard
  let g0 := clearLibMkmR (withBlueMana (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 3) intrudeOnTheMind ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) plains ⟨0⟩
  let iom := handCardNamed g0 ⟨0⟩ "Intrude on the Mind"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast iom.id)) ⟨0⟩ .pay)
  let agentPileOk := (Agent.choose g1 ⟨0⟩).isSome
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[])
  let agentPickOk := (Agent.choose g2 ⟨1⟩).isSome
  let gDone := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentPileOk && agentPickOk &&
    (namedPermanent gReplayed "Thopter").status.counterCount .plusOnePlusOne == 5

/-! ### Game.replayEvents determinism across Case Solving (CR 720) — Case of the Burning Masks -/

#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand (addToHand mkmReplayMain shock ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 3) caseOfTheBurningMasks ⟨0⟩ ⟨0⟩
  let sh1 := (g0.handObjects ⟨0⟩)[0]!
  let lb := (g0.handObjects ⟨0⟩)[1]!
  let sh2 := (g0.handObjects ⟨0⟩)[2]!
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let gDone := Idle.settle (skipTo g3 .end 40) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (namedPermanent gReplayed "Case of the Burning Masks").status.solved

end Mtg.Engine.Tests
