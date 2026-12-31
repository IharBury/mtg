import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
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

/-! ### Counter-exile destinations — No More Lies, Syncopate, Force of Negation, Thranduil's Decree -/

private def gyObjsMkmR (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (·.zone == Zone.graveyard p)

-- 1. No More Lies exiles countered permanent spells (Quantum Riddler) AND countered
--    instants/sorceries (Practiced Offense, Daydream) when controller declines to pay {3};
--    paying {3} lets the spell resolve normally to graveyard.
#guard
  -- 1a. Permanent spell (Quantum Riddler) countered by No More Lies -> exiled, not in graveyard.
  let g0 := withBlueMana (withWhiteMana (withBlueMana
    (addToHand (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 3) quantumRiddler ⟨0⟩) noMoreLies ⟨1⟩)
    ⟨0⟩ 2) ⟨1⟩ 1) ⟨1⟩ 1
  let qr := handCardNamed g0 ⟨0⟩ "Quantum Riddler"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast qr.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let qrStackId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let nml := handCardNamed g2 ⟨1⟩ "No More Lies"
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast nml.id)) ⟨1⟩ (.target (.card qrStackId))) ⟨1⟩ .pay
  let g4 := passBoth g3
  let gDone := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let permanentExiled :=
    (exileObjsMkmR gDone).any (·.printed.name == "Quantum Riddler") &&
    !(gyObjsMkmR gDone ⟨0⟩).any (·.printed.name == "Quantum Riddler") &&
    !hasPermanentMkmR gDone ⟨0⟩ "Quantum Riddler" &&
    (exileObjsMkmR gReplayed).any (·.printed.name == "Quantum Riddler") &&
    !(gyObjsMkmR gReplayed ⟨0⟩).any (·.printed.name == "Quantum Riddler")

  -- 1b. Sorcery spell (Practiced Offense) countered by No More Lies -> exiled, NOT in graveyard.
  let gp0 := addPermanent (withBlueMana (withWhiteMana (withWhiteMana
    (addToHand (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 2) practicedOffense ⟨0⟩) noMoreLies ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 1) ⟨1⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearP := namedPermanent gp0 "Grizzly Bears"
  let po := handCardNamed gp0 ⟨0⟩ "Practiced Offense"
  let gp1 := mustApply (mustApply (mustApply (mustApply gp0 ⟨0⟩ (.cast po.id))
    ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent bearP.id))) ⟨0⟩ .pay
  let poStackId := gp1.stack[0]!.objectId
  let gp2 := mustApply gp1 ⟨0⟩ .pass
  let nmlP := handCardNamed gp2 ⟨1⟩ "No More Lies"
  let gp3 := mustApply (mustApply (mustApply gp2 ⟨1⟩ (.cast nmlP.id)) ⟨1⟩ (.target (.card poStackId))) ⟨1⟩ .pay
  let gp4 := passBoth gp3
  let gpDone := Idle.settle (mustApply gp4 ⟨0⟩ .decline) 40
  let gpReplayed := gp0.replayEvents (gpDone.events.extract gp0.events.size gpDone.events.size)
  let practicedExiled :=
    (exileObjsMkmR gpDone).any (·.printed.name == "Practiced Offense") &&
    !(gyObjsMkmR gpDone ⟨0⟩).any (·.printed.name == "Practiced Offense") &&
    (namedPermanent gpDone "Grizzly Bears").status.counterCount .plusOnePlusOne == 0 &&
    (exileObjsMkmR gpReplayed).any (·.printed.name == "Practiced Offense") &&
    !(gyObjsMkmR gpReplayed ⟨0⟩).any (·.printed.name == "Practiced Offense")

  -- 1c. Sorcery spell (Daydream) countered by No More Lies -> exiled, NOT in graveyard;
  --     and when P0 DOES pay {3}, Daydream resolves normally and goes to P0's graveyard.
  let gd0 := addPermanent (withBlueMana (withWhiteMana (withWhiteMana
    (addToHand (addToHand mkmReplayMain daydream ⟨0⟩) noMoreLies ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 1) ⟨1⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearD := namedPermanent gd0 "Grizzly Bears"
  let dd := handCardNamed gd0 ⟨0⟩ "Daydream"
  let gd1 := mustApply (mustApply (mustApply gd0 ⟨0⟩ (.cast dd.id))
    ⟨0⟩ (.target (.permanent bearD.id))) ⟨0⟩ .pay
  let ddStackId := gd1.stack[0]!.objectId
  let gd2 := mustApply gd1 ⟨0⟩ .pass
  let nmlD := handCardNamed gd2 ⟨1⟩ "No More Lies"
  let gd3 := mustApply (mustApply (mustApply gd2 ⟨1⟩ (.cast nmlD.id)) ⟨1⟩ (.target (.card ddStackId))) ⟨1⟩ .pay
  let gd4 := passBoth gd3
  let gdDeclined := Idle.settle (mustApply gd4 ⟨0⟩ .decline) 40
  let gdReplayed := gd0.replayEvents (gdDeclined.events.extract gd0.events.size gdDeclined.events.size)
  let daydreamExiled :=
    (exileObjsMkmR gdDeclined).any (·.printed.name == "Daydream") &&
    !(gyObjsMkmR gdDeclined ⟨0⟩).any (·.printed.name == "Daydream") &&
    (namedPermanent gdDeclined "Grizzly Bears").status.counterCount .plusOnePlusOne == 0 &&
    (exileObjsMkmR gdReplayed).any (·.printed.name == "Daydream") &&
    !(gyObjsMkmR gdReplayed ⟨0⟩).any (·.printed.name == "Daydream")
  let gdPaid0 := gd4.addMana ⟨0⟩ .colorless 3
  let gdPaid := Idle.settle (mustApply gdPaid0 ⟨0⟩ .accept) 40
  let daydreamPaidResolved :=
    !(exileObjsMkmR gdPaid).any (·.printed.name == "Daydream") &&
    (gyObjsMkmR gdPaid ⟨0⟩).any (·.printed.name == "Daydream") &&
    (namedPermanent gdPaid "Grizzly Bears").status.counterCount .plusOnePlusOne == 1

  permanentExiled && practicedExiled && daydreamExiled && daydreamPaidResolved

-- 2. Syncopate and Force of Negation also exile countered instants/sorceries (not graveyard).
#guard
  -- 2a. Syncopate (X = 2) countering Lightning Bolt -> exiled.
  let gs0 := withBlueMana (withRedMana
    (addToHand (addToHand (mkmReplayMain.addMana ⟨1⟩ .colorless 2) lightningBolt ⟨0⟩) syncopate ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 1
  let lb := handCardNamed gs0 ⟨0⟩ "Lightning Bolt"
  let gs1 := mustApply (mustApply (mustApply gs0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let lbStackId := gs1.stack[0]!.objectId
  let gs2 := mustApply gs1 ⟨0⟩ .pass
  let syn := handCardNamed gs2 ⟨1⟩ "Syncopate"
  let gs3 := mustApply (mustApply (mustApply (mustApply gs2 ⟨1⟩ (.cast syn.id))
    ⟨1⟩ (.chooseX 2)) ⟨1⟩ (.target (.card lbStackId))) ⟨1⟩ .pay
  let gs4 := passBoth gs3
  let gsDone := Idle.settle (mustApply gs4 ⟨0⟩ .decline) 40
  let syncopateExiled :=
    (exileObjsMkmR gsDone).any (·.printed.name == "Lightning Bolt") &&
    !(gyObjsMkmR gsDone ⟨0⟩).any (·.printed.name == "Lightning Bolt")

  -- 2b. Force of Negation countering Shock -> exiled.
  let gf0 := withBlueMana (withRedMana
    (addToHand (addToHand (mkmReplayMain.addMana ⟨1⟩ .colorless 1) shock ⟨0⟩) forceOfNegation ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 2
  let sh := handCardNamed gf0 ⟨0⟩ "Shock"
  let gf1 := mustApply (mustApply (mustApply gf0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shStackId := gf1.stack[0]!.objectId
  let gf2 := mustApply gf1 ⟨0⟩ .pass
  let fon := handCardNamed gf2 ⟨1⟩ "Force of Negation"
  let gf3 := mustApply (mustApply (mustApply gf2 ⟨1⟩ (.cast fon.id))
    ⟨1⟩ (.target (.card shStackId))) ⟨1⟩ .pay
  let gfDone := Idle.settle gf3 40
  let fonExiled :=
    (exileObjsMkmR gfDone).any (·.printed.name == "Shock") &&
    !(gyObjsMkmR gfDone ⟨0⟩).any (·.printed.name == "Shock")

  syncopateExiled && fonExiled

-- 3. Thranduil's Decree ONLY exiles permanent spells (granting free cast while exiled) and
--    sends countered instants/sorceries to their owner's graveyard (never granting free cast,
--    even if another replacement effect like Rest in Peace exiles the instant instead).
#guard
  -- 3a. Permanent spell (Grizzly Bears) -> exiled with free-cast permission for P1.
  let gt0 := withBlueMana (withGreenMana
    (addToHand (addToHand (mkmReplayMain.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨0⟩) thranduilsDecree ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 6
  let bear := handCardNamed gt0 ⟨0⟩ "Grizzly Bears"
  let gt1 := mustApply (mustApply gt0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  let bearStackId := gt1.stack[0]!.objectId
  let gt2 := mustApply gt1 ⟨0⟩ .pass
  let dec := handCardNamed gt2 ⟨1⟩ "Thranduil's Decree"
  let gt3 := mustApply (mustApply (mustApply gt2 ⟨1⟩ (.cast dec.id)) ⟨1⟩ (.target (.card bearStackId))) ⟨1⟩ .pay
  let gtDone := Idle.settle gt3 40
  let permExiledFree :=
    match (exileObjsMkmR gtDone).find? (·.printed.name == "Grizzly Bears") with
    | some exBear => !(gyObjsMkmR gtDone ⟨0⟩).any (·.printed.name == "Grizzly Bears") &&
        gtDone.mayPlayFromExile ⟨1⟩ exBear
    | none => false

  -- 3b. Instant spell (Lightning Bolt) -> goes to P0's graveyard, NOT exile.
  let gi0 := withBlueMana (withRedMana
    (addToHand (addToHand mkmReplayMain lightningBolt ⟨0⟩) thranduilsDecree ⟨1⟩)
    ⟨0⟩ 1) ⟨1⟩ 6
  let lb := handCardNamed gi0 ⟨0⟩ "Lightning Bolt"
  let gi1 := mustApply (mustApply (mustApply gi0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let lbStackId := gi1.stack[0]!.objectId
  let gi2 := mustApply gi1 ⟨0⟩ .pass
  let decI := handCardNamed gi2 ⟨1⟩ "Thranduil's Decree"
  let gi3 := mustApply (mustApply (mustApply gi2 ⟨1⟩ (.cast decI.id)) ⟨1⟩ (.target (.card lbStackId))) ⟨1⟩ .pay
  let giDone := Idle.settle gi3 40
  let instantToGy :=
    !(exileObjsMkmR giDone).any (·.printed.name == "Lightning Bolt") &&
    (gyObjsMkmR giDone ⟨0⟩).any (·.printed.name == "Lightning Bolt")

  -- 3c. Instant spell (Lightning Bolt) with Rest in Peace on battlefield -> exiled by Rest in Peace,
  --     NOT by Thranduil's Decree, so P1 does NOT get free-cast permission.
  let ripDef : CardDef := fromOracle [
    "Rest in Peace Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]
  let gr0 := addPermanent gi0 ripDef ⟨0⟩ ⟨0⟩
  let lbR := handCardNamed gr0 ⟨0⟩ "Lightning Bolt"
  let gr1 := mustApply (mustApply (mustApply gr0 ⟨0⟩ (.cast lbR.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let lbRStackId := gr1.stack[0]!.objectId
  let gr2 := mustApply gr1 ⟨0⟩ .pass
  let decR := handCardNamed gr2 ⟨1⟩ "Thranduil's Decree"
  let gr3 := mustApply (mustApply (mustApply gr2 ⟨1⟩ (.cast decR.id)) ⟨1⟩ (.target (.card lbRStackId))) ⟨1⟩ .pay
  let grDone := Idle.settle gr3 40
  let ripNoFreeCast :=
    match (exileObjsMkmR grDone).find? (·.printed.name == "Lightning Bolt") with
    | some exLb => !grDone.mayPlayFromExile ⟨1⟩ exLb
    | none => false

  permExiledFree && instantToGy && ripNoFreeCast

end Mtg.Engine.Tests
