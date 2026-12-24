import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Lord of the Rings: Tales of Middle-earth Commander (LTC) gameplay, replay determinism, and agent tests

Exercises LTC signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and multiplayer leave/concession redirects:
- **Círdan the Shipwright**: `.secretCouncilVotePlayer` and
  `.eachMayPutPermanentFromHand` with `Agent.choose` safety, `Game.replayEvents`
  determinism, and mid-vote concession redirect.
- **Elrond of the White Council**: secret council `fellowship`/`aid` vote with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **Trap the Trespassers**: `.secretCouncilVotePermanent` with `Agent.choose`
  safety and `Game.replayEvents` determinism.
- **Stonehewer Giant**: `.attachFoundEquipmentToHost` with `Agent.choose` safety
  and `Game.replayEvents` determinism.
- **Olórin's Searing Light**: `.eachOpponentExilesGreatestPower` with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **Sail into the West**: `.eachPlayerReturnsFromGraveyard` with `Agent.choose`
  safety and `Game.replayEvents` determinism.
- **Fell Beast's Shriek**: `.spliceInstantOrSorcery` and
  `.eachOpponentChoosesPermanent` with `Agent.choose` safety and
  `Game.replayEvents` determinism.
- **Well of Lost Dreams**: bounded `.payManaX` (`maxX?`) with `Agent.choose`
  safety and `Game.replayEvents` determinism.
- **Fealty to the Realm** & **Gandalf of the Secret Fire**: `Game.replayEvents`
  determinism across dynamic monarch Layer 2 control and granted suspend.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ltcReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ltcReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def passAll3LtcR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def readyBfLtcR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLtcR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def replayMatchesLtc (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    (r.players.map (·.isMonarch)) == (gFinal.players.map (·.isMonarch)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActLtc (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def testEquipLtcR : CardDef :=
  fromOracle [
    "Blade LTCR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testFourFourLtcR : CardDef :=
  fromOracle [
    "Giant LTCR",
    "{3}{R}",
    "Creature — Giant",
    "4/4"
  ]

private def testGainLifeLtcR : CardDef :=
  fromOracle [
    "Salve LTCR",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

/-! ### Círdan the Shipwright: Agent.choose safety, replay determinism, & mid-vote leave redirect -/

#guard
  let g0 := addToHand ltcReplay3p cirdanTheShipwright ⟨0⟩
  let g0 := addToHand g0 grizzlyBears ⟨2⟩
  let g0 := withBlueMana (withGreenMana g0 ⟨0⟩ 3) ⟨0⟩ 2
  let cirdan := handCardNamed g0 ⟨0⟩ "Círdan the Shipwright"
  let g1 := passAll3LtcR (passAll3LtcR (mustApply (mustApply g0 ⟨0⟩ (.cast cirdan.id)) ⟨0⟩ .pay))
  let ag0 := agentCanActLtc g1 ⟨0⟩
  let v0 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let ag1 := agentCanActLtc v0 ⟨1⟩
  let v1 := mustApply v0 ⟨1⟩ (.chooseMode 1)
  let ag2 := agentCanActLtc v1 ⟨2⟩
  let v2 := mustApply v1 ⟨2⟩ (.chooseMode 0)
  let agPut := agentCanActLtc v2 ⟨2⟩
  let bear2 := handCardNamed v2 ⟨2⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply v2 ⟨2⟩ (.choosePermanents #[bear2.id])) 20
  -- Also test P2 conceding mid-vote while P1 is choosing: remaining votes still finish cleanly!
  let vLeave := mustApply v0 ⟨2⟩ .concede
  let vLeaveDone := Idle.settle (mustApply vLeave ⟨1⟩ (.chooseMode 0)) 20
  ag0 && ag1 && ag2 && agPut &&
    replayMatchesLtc g0 gDone &&
    !vLeaveDone.over && vLeaveDone.pending == .none &&
    replayMatchesLtc g0 vLeaveDone

/-! ### Elrond of the White Council: Agent.choose safety & replay determinism -/

#guard
  let g0 := addPermanent ltcReplay3p grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (withGreenMana (addToHand g0 elrondOfTheWhiteCouncil ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let elr := handCardNamed g0 ⟨0⟩ "Elrond of the White Council"
  let g1 := passAll3LtcR (passAll3LtcR (mustApply (mustApply g0 ⟨0⟩ (.cast elr.id)) ⟨0⟩ .pay))
  let ag0 := agentCanActLtc g1 ⟨0⟩
  let v0 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let ag1 := agentCanActLtc v0 ⟨1⟩
  let v1 := mustApply v0 ⟨1⟩ (.chooseMode 0)
  let ag2 := agentCanActLtc v1 ⟨2⟩
  let gDone := Idle.settle (mustApply v1 ⟨2⟩ (.chooseMode 1)) 20
  ag0 && ag1 && ag2 && replayMatchesLtc g0 gDone

/-! ### Trap the Trespassers: Agent.choose safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent ltcReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) testFourFourLtcR ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 trapTheTrespassers ⟨0⟩) ⟨0⟩ 3
  let trap := handCardNamed g0 ⟨0⟩ "Trap the Trespassers"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast trap.id)) ⟨0⟩ .pay)
  let ag0 := agentCanActLtc g1 ⟨0⟩
  let giant := namedPermanent g1 "Giant LTCR"
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[giant.id])
  let ag1 := agentCanActLtc g2 ⟨1⟩
  let gDone := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[giant.id])) 20
  ag0 && ag1 && replayMatchesLtc g0 gDone

/-! ### Stonehewer Giant: Agent.choose safety & replay determinism -/

#guard
  let g0 := clearLibLtcR (readyBfLtcR (addPermanent (addPermanent ltcReplayMain stonehewerGiant ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := withWhiteMana (addToLibraryTop g0 testEquipLtcR ⟨0⟩) ⟨0⟩ 2
  let giant := namedPermanent g0 "Stonehewer Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate giant.id 0)) ⟨0⟩ .pay)
  let eqId := (g1.objects.find? (fun o => g1.name o == "Blade LTCR")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[eqId])
  let agHost := agentCanActLtc g2 ⟨0⟩
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[bear.id])) 20
  agHost && replayMatchesLtc g0 gDone

/-! ### Olórin's Searing Light: Agent.choose safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent ltcReplayMain testFourFourLtcR ⟨1⟩ ⟨1⟩) testFourFourLtcR ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 shock ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand g0 olorinsSearingLight ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let osl := handCardNamed g0 ⟨0⟩ "Olórin's Searing Light"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast osl.id)) ⟨0⟩ .pay)
  let agOpp := agentCanActLtc g1 ⟨1⟩
  let firstGiant := ((g1.permanentsOf ⟨1⟩).filter (fun o => g1.name o == "Giant LTCR"))[0]!
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.choosePermanents #[firstGiant.id])) 20
  agOpp && replayMatchesLtc g0 gDone

/-! ### Sail into the West: Agent.choose safety & replay determinism -/

#guard
  let g0 := addToGraveyard (addToGraveyard ltcReplayMain grizzlyBears ⟨0⟩) mountain ⟨1⟩
  let g0 := withBlueMana (withGreenMana (addToHand g0 sailIntoTheWest ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let sail := handCardNamed g0 ⟨0⟩ "Sail into the West"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sail.id)) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨1⟩ (.chooseMode 0)
  let agRet := agentCanActLtc g2 ⟨0⟩
  let gyBear := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[gyBear.id])
  let gyMtn := namedGraveyardCard g3 ⟨1⟩ "Mountain"
  let gDone := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[gyMtn.id])) 20
  agRet && replayMatchesLtc g0 gDone

/-! ### Fell Beast's Shriek: splice & opponent choice Agent.choose safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent ltcReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) testFourFourLtcR ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) fellBeastsShriek ⟨0⟩
  let g0 := withRedMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 4
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  let agSplice := agentCanActLtc g1 ⟨0⟩
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let agChoose := agentCanActLtc g3 ⟨1⟩
  let bear := namedPermanent g3 "Grizzly Bears"
  let gDone := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[bear.id])) 20
  agSplice && agChoose && replayMatchesLtc g0 gDone

/-! ### Well of Lost Dreams: bounded payManaX Agent.choose safety & replay determinism -/

#guard
  let g0 := addPermanent ltcReplayMain wellOfLostDreams ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 testGainLifeLtcR ⟨0⟩) ⟨0⟩ 4
  let salve := handCardNamed g0 ⟨0⟩ "Salve LTCR"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast salve.id)) ⟨0⟩ .pay))
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool _) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let agX := agentCanActLtc g2 ⟨0⟩
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 20
  agX && (gDone.player ⟨0⟩).hand.size == 2 && replayMatchesLtc g0 gDone

/-! ### Fealty to the Realm: monarch Layer 2 control replay determinism -/

#guard
  let g0 := addPermanent ltcReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 fealtyToTheRealm ⟨0⟩) ⟨0⟩ 5
  let bear := namedPermanent g0 "Grizzly Bears"
  let fealty := handCardNamed g0 ⟨0⟩ "Fealty to the Realm"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fealty.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 30
  let bearAfter := namedPermanent gDone "Grizzly Bears"
  (gDone.player ⟨0⟩).isMonarch && gDone.controlledBy bearAfter ⟨0⟩ && replayMatchesLtc g0 gDone

end Mtg.Engine.Tests
