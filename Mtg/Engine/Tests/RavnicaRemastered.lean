import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Ravnica Remastered (RVR) gameplay, replay determinism, and agent tests

Exercises *Ravnica Remastered* (RVR) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Nicol Bolas, Dragon-God**: 3-player APNAP `+1` simultaneous exile + `Agent.choose` +
  mid-prompt opponent concession resume + `Game.replayEvents`.
- **Niv-Mizzet Reborn**: ETB `takeOnePerExactColorPair` with duplicate/unique Guild pairs +
  `Agent.choose` + `Game.replayEvents`.
- **Seal of the Guildpact**: `asEntersChooseTwoColors` + `Agent.choose` + generic cost
  reduction + `Game.replayEvents`.
- **Simic Guildmage**: `{1}{U}` `moveAuraToAnotherSameController` + `Agent.choose` +
  `Game.replayEvents`.
- **Blind Hunter** (CR 702.55a Haunt): ETB drain → death exile haunting target creature →
  haunted creature death exile trigger + `Game.replayEvents`.
- **Sky Hussar** (CR 702.57a Forecast): upkeep hand reveal + tap two W/U creatures +
  `Game.replayEvents`.
- **Aetherplasm**: block trigger bounce-to-hand + put creature onto battlefield blocking +
  `Game.replayEvents`.
- **Ral Zarek**: `-7` five uncalled coin flips → extra turns + `Game.replayEvents`.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def rvrReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def rvrReplayThreeMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfRvrR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentRvrR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def clearLibRvrR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def passThreeRvrR (g : Game) : Game :=
  mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def testAuraRvrR : CardDef :=
  fromOracle [
    "Aura Test RVR",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testWhiteBlueCreatureRvrR : CardDef :=
  fromOracle [
    "Azorius Bear RVR",
    "{W}{U}",
    "Creature — Bird",
    "2/2"
  ]

private def testWhiteBlueCreature2RvrR : CardDef :=
  fromOracle [
    "Azorius Scout RVR",
    "{W}{U}",
    "Creature — Human",
    "1/3"
  ]

private def testBlackRedCreatureRvrR : CardDef :=
  fromOracle [
    "Rakdos Imp RVR",
    "{B}{R}",
    "Creature — Imp",
    "2/1"
  ]

/-! ### 1. Nicol Bolas, Dragon-God (+1): 3-player APNAP exile, Agent.choose & replay -/

#guard
  let g0 :=
    addPermanent
      (addToHand
        (addPermanent
          (addToHand (addPermanent rvrReplayThreeMain nicolBolasDragonGod ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩)
          hillGiant ⟨1⟩ ⟨1⟩)
        grayOgre ⟨2⟩)
      canyonMinotaur ⟨2⟩ ⟨2⟩
  let bolas := namedPermanent g0 "Nicol Bolas, Dragon-God"
  let gAct := mustApply g0 ⟨0⟩ (.activate bolas.id 0)
  let gP1 := passThreeRvrR gAct
  let agentOk1 := (Agent.choose gP1 ⟨1⟩).isSome
  let b1 := (handCardNamed gP1 ⟨1⟩ "Grizzly Bears").id
  let gP2 := mustApply gP1 ⟨1⟩ (.choosePermanents #[b1])
  let agentOk2 := (Agent.choose gP2 ⟨2⟩).isSome
  -- Before opponent 2 finishes choosing, Grizzly Bears is still in opponent 1's hand (simultaneous exile!)
  let stillInHandBeforeSimul := (gP2.handObjects ⟨1⟩).any (·.id == b1)
  let c2 := (namedPermanent gP2 "Canyon Minotaur").id
  let gDone := Idle.settle (mustApply gP2 ⟨2⟩ (.choosePermanents #[c2])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk1 && agentOk2 && stillInHandBeforeSimul &&
    (gDone.player ⟨0⟩).hand.size == 1 &&
    (gRep.player ⟨0⟩).hand.size == 1 &&
    !(gRep.handObjects ⟨1⟩).any (fun o => gRep.name o == "Grizzly Bears") &&
    !hasPermanentRvrR gRep ⟨2⟩ "Canyon Minotaur" &&
    hasPermanentRvrR gRep ⟨1⟩ "Hill Giant" &&
    (gRep.handObjects ⟨2⟩).any (fun o => gRep.name o == "Gray Ogre")

/-! ### 2. Nicol Bolas, Dragon-God (+1): 3-player mid-prompt concession resume -/

#guard
  let g0 :=
    addPermanent
      (addToHand
        (addPermanent
          (addToHand (addPermanent rvrReplayThreeMain nicolBolasDragonGod ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩)
          hillGiant ⟨1⟩ ⟨1⟩)
        grayOgre ⟨2⟩)
      canyonMinotaur ⟨2⟩ ⟨2⟩
  let bolas := namedPermanent g0 "Nicol Bolas, Dragon-God"
  let gAct := mustApply g0 ⟨0⟩ (.activate bolas.id 0)
  let gP1 := passThreeRvrR gAct
  -- Opponent 1 concedes while prompted; engine skips them and prompts opponent 2 cleanly!
  let gAfterConcede := mustApply gP1 ⟨1⟩ .concede
  let agentOk2 := (Agent.choose gAfterConcede ⟨2⟩).isSome
  let c2 := (namedPermanent gAfterConcede "Canyon Minotaur").id
  let gDone := Idle.settle (mustApply gAfterConcede ⟨2⟩ (.choosePermanents #[c2])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk2 && !gDone.over &&
    !hasPermanentRvrR gDone ⟨2⟩ "Canyon Minotaur" &&
    !hasPermanentRvrR gRep ⟨2⟩ "Canyon Minotaur" &&
    (gRep.handObjects ⟨2⟩).any (fun o => gRep.name o == "Gray Ogre")

/-! ### 3. Niv-Mizzet Reborn: takeOnePerExactColorPair, Agent.choose & replay -/

#guard
  let gBase := clearLibRvrR rvrReplayMain ⟨0⟩
  -- Put 4 cards on top of library: two W/U cards (triggers prompt), one B/R card (auto-taken), one monocolor G (rest)
  let gLib :=
    addToLibraryTop
      (addToLibraryTop
        (addToLibraryTop
          (addToLibraryTop gBase grizzlyBears ⟨0⟩)
          testBlackRedCreatureRvrR ⟨0⟩)
        testWhiteBlueCreature2RvrR ⟨0⟩)
      testWhiteBlueCreatureRvrR ⟨0⟩
  let g0 :=
    withGreenMana (withRedMana (withBlackMana (withBlueMana (withWhiteMana
      (addToHand gLib nivMizzetReborn ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let niv := handCardNamed g0 ⟨0⟩ "Niv-Mizzet Reborn"
  let gEtb := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast niv.id)) ⟨0⟩ .pay)
  let gPrompt := passBoth gEtb
  let agentOk := (Agent.choose gPrompt ⟨0⟩).isSome
  let azId :=
    match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]!
    | _ => panic! "expected Niv-Mizzet Reborn color-pair choice"
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[azId])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    (gDone.player ⟨0⟩).hand.size == 2 &&
    (gRep.player ⟨0⟩).hand.size == 2 &&
    (gRep.handObjects ⟨0⟩).any (fun o => gRep.name o == "Rakdos Imp RVR") &&
    (gRep.player ⟨0⟩).library.size == 2

/-! ### 4. Seal of the Guildpact: asEntersChooseTwoColors, Agent.choose & replay -/

#guard
  let g0 :=
    withGreenMana (withWhiteMana (withBlueMana
      (addToHand (addToHand (rvrReplayMain.addMana ⟨0⟩ .colorless 5) sealOfTheGuildpact ⟨0⟩)
        skyHussar ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let sealCard := handCardNamed g0 ⟨0⟩ "Seal of the Guildpact"
  let gPrompt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sealCard.id)) ⟨0⟩ .pay)
  let agentOk := (Agent.choose gPrompt ⟨0⟩).isSome
  -- Index 0 is (white, blue), matching Sky Hussar ({3}{W}{U} -> {1}{W}{U})
  let gAfter := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 0)) 40
  let sealBf := namedPermanent gAfter "Seal of the Guildpact"
  let hussar := handCardNamed gAfter ⟨0⟩ "Sky Hussar"
  let reducedCost := gAfter.playManaCost hussar hussar.printed
  let gRep := g0.replayEvents (gAfter.events.extract g0.events.size gAfter.events.size)
  let sealRep := namedPermanent gRep "Seal of the Guildpact"
  agentOk &&
    sealBf.status.chosenColors.contains .white &&
    sealBf.status.chosenColors.contains .blue &&
    !sealBf.status.chosenColors.contains .red &&
    reducedCost.genericCount == 1 &&
    sealRep.status.chosenColors == sealBf.status.chosenColors

/-! ### 5. Simic Guildmage ({1}{U}): moveAuraToAnotherSameController, Agent.choose & replay -/

#guard
  let gBase :=
    addPermanent (addPermanent (addPermanent (addPermanent rvrReplayMain
      simicGuildmage ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent gBase "Grizzly Bears"
  let g0 := withBlueMana (addAttachedAura gBase testAuraRvrR bears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gm := namedPermanent g0 "Simic Guildmage"
  let aura := namedPermanent g0 "Aura Test RVR"
  let gStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate gm.id 1)) ⟨0⟩ (.target (.permanent aura.id))) ⟨0⟩ .pay
  let gPrompt := passBoth gStack
  let agentOk := (Agent.choose gPrompt ⟨0⟩).isSome
  let giant := namedPermanent gPrompt "Hill Giant"
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[giant.id])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    (namedPermanent gDone "Aura Test RVR").attachedTo == some giant.id &&
    (namedPermanent gRep "Aura Test RVR").attachedTo == some (namedPermanent gRep "Hill Giant").id

/-! ### 6. Blind Hunter (CR 702.55a Haunt): full haunt lifecycle + replay -/

#guard
  let g0 :=
    withBlackMana (withWhiteMana (withRedMana
      (addToHand (addToHand (addToHand (addPermanent rvrReplayMain grizzlyBears ⟨1⟩ ⟨1⟩)
        blindHunter ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 3
  let hunter := handCardNamed g0 ⟨0⟩ "Blind Hunter"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hunter.id)) ⟨0⟩ .pay)
  -- ETB trigger targets opponent ⟨1⟩: 20 -> 18, ⟨0⟩ 20 -> 22
  let gEtb := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let lifeAfterEtb := (gEtb.player ⟨1⟩).life == 18 && (gEtb.player ⟨0⟩).life == 22
  -- Kill Blind Hunter with Shock -> Haunt dies trigger targets Grizzly Bears
  let hunterBf := namedPermanent gEtb "Blind Hunter"
  let bearsBf := namedPermanent gEtb "Grizzly Bears"
  let sh := handCardNamed gEtb ⟨0⟩ "Shock"
  let gKillH := passBoth (mustApply (proposeTargeted gEtb ⟨0⟩ sh.id (.permanent hunterBf.id)) ⟨0⟩ .pay)
  let gHaunt := Idle.settle (mustApply gKillH ⟨0⟩ (.target (.permanent bearsBf.id))) 40
  let hauntedOk := gHaunt.objects.any (fun o =>
    o.zone == .exile && gHaunt.name o == "Blind Hunter" && o.status.hauntingId == some bearsBf.id)
  -- Kill haunted Grizzly Bears with Lightning Bolt -> exile-zone trigger fires!
  let bolt := handCardNamed gHaunt ⟨0⟩ "Lightning Bolt"
  let gKillB := passBoth (mustApply (proposeTargeted gHaunt ⟨0⟩ bolt.id (.permanent bearsBf.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply gKillB ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  lifeAfterEtb && hauntedOk &&
    (gDone.player ⟨1⟩).life == 16 && (gDone.player ⟨0⟩).life == 24 &&
    (gRep.player ⟨1⟩).life == 16 && (gRep.player ⟨0⟩).life == 24

/-! ### 7. Sky Hussar (CR 702.57a Forecast): upkeep reveal & tap + replay -/

#guard
  let gUp := skipTo (skipTo (skipTo started .end 40) .precombatMain 40) .upkeep 80
  let gUp := emptyHand gUp ⟨0⟩
  let g0 :=
    withBlueMana (withWhiteMana
      (addToHand (addPermanent (addPermanent gUp
        testWhiteBlueCreatureRvrR ⟨0⟩ ⟨0⟩) testWhiteBlueCreature2RvrR ⟨0⟩ ⟨0⟩) skyHussar ⟨0⟩)
      ⟨0⟩ 1) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Sky Hussar"
  let c1 := (namedPermanent g0 "Azorius Bear RVR").id
  let c2 := (namedPermanent g0 "Azorius Scout RVR").id
  let gAct := mustApply g0 ⟨0⟩ (.activate sh.id 0)
  let gTap := mustApply gAct ⟨0⟩ (.choosePermanents #[c1, c2])
  let gDone := Idle.settle gTap 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  -- Sky Hussar remains in hand, plus 1 drawn card = 2 cards in hand, and both creatures tapped
  (gDone.player ⟨0⟩).hand.size == 2 &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Sky Hussar") &&
    (gRep.player ⟨0⟩).hand.size == 2 &&
    (namedPermanent gRep "Azorius Bear RVR").status.tapped &&
    (namedPermanent gRep "Azorius Scout RVR").status.tapped

/-! ### 8. Aetherplasm: block bounce + enter blocking + replay -/

#guard
  let gTurn1 := skipTo (skipTo started .end 40) .precombatMain 60
  let g0 := readyBfRvrR (addToHand
    (addPermanent (addPermanent (emptyHand gTurn1 ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) aetherplasm ⟨0⟩ ⟨0⟩)
    crawWurm ⟨0⟩)
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let giant := namedPermanent gDeclAtk "Hill Giant"
  let gAtk := passBoth (mustApply gDeclAtk ⟨1⟩ (.declareAttackers #[giant.id]))
  let plasm := namedPermanent gAtk "Aetherplasm"
  let gBlk := mustApply gAtk ⟨0⟩ (.declareBlockers #[(plasm.id, giant.id)])
  -- Resolve Aetherplasm's block trigger: accept bounce, then choose Craw Wurm from hand
  let gTrig := passBoth gBlk
  let gAcc := mustApply gTrig ⟨0⟩ .accept
  let wurm := handCardNamed gAcc ⟨0⟩ "Craw Wurm"
  let gPut := Idle.settle (mustApply gAcc ⟨0⟩ (.choosePermanents #[wurm.id])) 40
  let wurmBf := namedPermanent gPut "Craw Wurm"
  let gPost := skipTo gPut .postcombatMain 60
  let gRep := g0.replayEvents (gPost.events.extract g0.events.size gPost.events.size)
  wurmBf.status.blocking.contains giant.id &&
    (gPost.handObjects ⟨0⟩).any (fun o => gPost.name o == "Aetherplasm") &&
    hasPermanentRvrR gPost ⟨0⟩ "Craw Wurm" &&
    !hasPermanentRvrR gPost ⟨1⟩ "Hill Giant" &&
    (gPost.player ⟨0⟩).life == 20 &&
    hasPermanentRvrR gRep ⟨0⟩ "Craw Wurm" &&
    !hasPermanentRvrR gRep ⟨1⟩ "Hill Giant"

/-! ### 9. Ral Zarek (-7): 5 uncalled coin flips -> extra turns + replay -/

#guard
  let g0 := addPermanent rvrReplayMain ralZarek ⟨0⟩ ⟨0⟩
  let ral := namedPermanent g0 "Ral Zarek"
  let g7 := g0.addCounters ral .loyalty 7
  let gAct0 := mustApply (mustApply g7 ⟨0⟩ (.activate ral.id 2)) ⟨0⟩ .pass
  let gAct := match gAct0.apply ⟨1⟩ .pass with | .ok g' => g' | .error e => panic! e
  -- Supply 3 heads (0) and 2 tails (1) -> 3 extra turns
  let g1 := mustApply gAct ⟨0⟩ (.supplyIndex 0)
  let g2 := mustApply g1 ⟨0⟩ (.supplyIndex 1)
  let g3 := mustApply g2 ⟨0⟩ (.supplyIndex 0)
  let g4 := mustApply g3 ⟨0⟩ (.supplyIndex 1)
  let gDone := Idle.settle (mustApply g4 ⟨0⟩ (.supplyIndex 0)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let uncalledFlips := (gDone.events.extract g0.events.size gDone.events.size).filter fun ev =>
    match ev.change with
    | .rules (.player (.coinFlipped _ _ none)) => true
    | _ => false
  gDone.extraTurns.size == 3 &&
    gRep.extraTurns.size == 3 &&
    uncalledFlips.size == 5

end Mtg.Engine.Tests
