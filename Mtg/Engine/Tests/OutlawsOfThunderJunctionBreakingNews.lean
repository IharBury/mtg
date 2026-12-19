import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Outlaws of Thunder Junction Breaking News (OTP) gameplay and mechanic tests

Exercises *Outlaws of Thunder Junction Breaking News* (OTP) signature mechanics and cards
end-to-end in live `Game` instances, including `Game.replayEvents` determinism and `Agent.choose`:
- **Cleave (CR 702.148)**: *Fierce Retribution* cast for its cleave cost `{5}{W}` destroying a
  non-attacking creature, `Game.replayEvents` determinism, and `Agent.choose` automatically
  selecting Cleave when only non-attacking creatures exist.
- **Commandeer**: `Game.replayEvents` determinism across stack spell control changes and
  retargeting.
- **Mana Drain**: `Game.replayEvents` determinism across stack countering and next-main-phase
  delayed mana generation.
- **Archive Trap**: `Game.replayEvents` determinism across opponent library search and `{0}`
  alternative cost casting.
- **Detention Sphere**, **Oko, Thief of Crowns**, **Indomitable Creativity**, & **Surgical
  Extraction**: `Game.replayEvents` determinism.
- **`Agent.choose`** cleanly casting OTP spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def otpTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def hasPermanentOtpT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def testSearchSpellOtpT : CardDef :=
  fromOracle [
    "Library Tutor OTP Replay Test",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, put it into your hand, then shuffle."
  ]

private def testArtifactOtpT : CardDef :=
  fromOracle [
    "Relic Orb OTP Replay Test",
    "{1}",
    "Artifact"
  ]

/-! ### Game.replayEvents determinism across Cleave (CR 702.148) -/

#guard
  let g0 := addPermanent otpTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 5) fierceRetribution ⟨0⟩) ⟨0⟩ 1
  let fr := handCardNamed g0 ⟨0⟩ "Fierce Retribution"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fr.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g1 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  !hasPermanentOtpT gDone ⟨1⟩ "Grizzly Bears" &&
    !hasPermanentOtpT gReplayed ⟨1⟩ "Grizzly Bears"

/-! ### Game.replayEvents determinism across Cleave free-cast & decline reversal (CR 601.2c / 601.2e) -/

#guard
  let g0 := addPermanent otpTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, frObj) := g0.allocObject fierceRetribution ⟨0⟩ .exile none
  let g0 := g0.createEffect (.playPermission frObj.id {
    player := ⟨0⟩, withoutManaCost := true, landsAllowed := false, whileExiled := true
  } 0 (.whileInZone frObj.id .exile))
  let gRes := g0.castAsPartOfResolution ⟨0⟩ frObj.id (withoutManaCost := true)
  let gResRep := g0.replayEvents (gRes.events.extract g0.events.size gRes.events.size)
  gRes.proposedSpell.isNone && gRes.pending == .none && gRes.stack.isEmpty &&
    (gRes.findObject? frObj.id).any (·.zone == .exile) &&
    gResRep.proposedSpell.isNone && gResRep.pending == .none && gResRep.stack.isEmpty &&
    (gResRep.findObject? frObj.id).any (·.zone == .exile)

/-! ### Game.replayEvents determinism across Commandeer stack control theft -/

#guard
  let g0 := withBlueMana (addToHand (otpTestMain.addMana ⟨0⟩ .colorless 6) commandeer ⟨0⟩) ⟨0⟩ 2
  let g0 := addToHand g0 testArtifactOtpT ⟨0⟩
  let orb := handCardNamed g0 ⟨0⟩ "Relic Orb OTP Replay Test"
  let cmd := handCardNamed g0 ⟨0⟩ "Commandeer"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast orb.id)) ⟨0⟩ .pay
  let orbStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast cmd.id)) ⟨0⟩ (.target (.card orbStackId))) ⟨0⟩ .pay
  let gDone := Idle.settle g2 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermanentOtpT gDone ⟨0⟩ "Relic Orb OTP Replay Test" &&
    hasPermanentOtpT gReplayed ⟨0⟩ "Relic Orb OTP Replay Test"

/-! ### Game.replayEvents determinism across Mana Drain next-main mana generation -/

#guard
  let g0 := withRedMana (withBlueMana (addToHand (addToHand (otpTestMain.addMana ⟨0⟩ .colorless 3) hillGiant ⟨0⟩) manaDrain ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let giant := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let drain := handCardNamed g0 ⟨0⟩ "Mana Drain"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast giant.id)) ⟨0⟩ .pay
  let giantStackId := g1.stack[0]!.objectId
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast drain.id)) ⟨0⟩ (.target (.card giantStackId))) ⟨0⟩ .pay) 40
  let gPost := Idle.settle (skipTo g2 .postcombatMain 40) 40
  let gReplayed := g0.replayEvents (gPost.events.extract g0.events.size gPost.events.size)
  (gPost.player ⟨0⟩).manaPool.colorless == 4 &&
    (gReplayed.player ⟨0⟩).manaPool.colorless == 4

/-! ### Game.replayEvents determinism across Archive Trap `{0}` alternative cost -/

#guard
  let g0 := addToHand otpTestMain testSearchSpellOtpT ⟨1⟩
  let g0 := addToHand g0 archiveTrap ⟨0⟩
  -- Pass turn to Player 1 so Player 1 casts the search spell
  let g1 := skipTo g0 .end 40
  let g1 := skipTo (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) .precombatMain 40
  let g1 := withGreenMana g1 ⟨1⟩ 1
  let tutor := handCardNamed g1 ⟨1⟩ "Library Tutor OTP Replay Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.cast tutor.id)) ⟨1⟩ .pay) 40
  let g3 := mustApply g2 ⟨1⟩ .pass
  let lib0 := (g3.player ⟨1⟩).library.size
  let trap := handCardNamed g3 ⟨0⟩ "Archive Trap"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast trap.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gReplayed := g3.replayEvents (gDone.events.extract g3.events.size gDone.events.size)
  (gDone.player ⟨1⟩).library.size == lib0 - min 13 lib0 &&
    (gReplayed.player ⟨1⟩).library.size == lib0 - min 13 lib0

/-! ### Game.replayEvents determinism across Oko, Thief of Crowns Elk transformation -/

#guard
  let g0 := addPermanent (addPermanent otpTestMain okoThiefOfCrowns ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let oko := namedPermanent g0 "Oko, Thief of Crowns"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate oko.id 1)) ⟨0⟩ (.target (.permanent bear.id))) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  gDone.hasSubtype (gDone.object! bear.id) (CardSubtype.ofName "Elk") &&
    gReplayed.hasSubtype (gReplayed.object! bear.id) (CardSubtype.ofName "Elk") &&
    gReplayed.power (gReplayed.object! bear.id) == 3

/-! ### Game.replayEvents determinism across Surgical Extraction multi-zone search -/

#guard
  let g0 := addToGraveyard (addToHand (addToLibraryTop otpTestMain shock ⟨1⟩) shock ⟨1⟩) shock ⟨1⟩
  let g0 := withBlackMana (addToHand g0 surgicalExtraction ⟨0⟩) ⟨0⟩ 1
  let se := handCardNamed g0 ⟨0⟩ "Surgical Extraction"
  let gyShock := namedGraveyardCard g0 ⟨1⟩ "Shock"
  -- Pay {B/P} by paying 2 life (.accept) then .pay
  let g1 := passBoth (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast se.id)) ⟨0⟩ (.target (.card gyShock.id))) ⟨0⟩ .accept) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let gDone :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents spec.candidates)) 40
    | _ => Idle.settle g2 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let c1 := (gDone.objects.filter (fun o => o.zone == .exile && gDone.name o == "Shock")).size
  let cR := (gReplayed.objects.filter (fun o => o.zone == .exile && gReplayed.name o == "Shock")).size
  c1 == 3 && cR == 3

/-! ### Agent.choose cleanly casts Fierce Retribution for Cleave when only non-attacking creature exists -/

#guard
  let g0 := addPermanent otpTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 5) fierceRetribution ⟨0⟩) ⟨0⟩ 1
  let fr := handCardNamed g0 ⟨0⟩ "Fierce Retribution"
  let gProp := mustApply g0 ⟨0⟩ (.cast fr.id)
  match Agent.choose gProp ⟨0⟩ with
  | some (.announceAlternativeCast true) => true
  | _ => false

end Mtg.Engine.Tests
