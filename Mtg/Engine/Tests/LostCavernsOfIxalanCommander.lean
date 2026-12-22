import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Lost Caverns of Ixalan Commander (LCC) gameplay, replay determinism, and agent tests

Exercises *The Lost Caverns of Ixalan Commander* (LCC) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Altar of the Wretched // Wretched Bonemass** (CR 702.167 Craft): exile creatures from
  battlefield + graveyard, dynamic `*/*` total power, keyword sharing + `Agent.choose` + replay.
- **Eye of Ojer Taq // Apex Observatory** (CR 702.167 Craft with shared card type): cost
  validation, as-enters shared card type choice, next spell of chosen type cast free +
  `Agent.choose` + replay.
- **Paleontologist's Pick-Axe // Dinosaur Headdress** (CR 702.167 Craft): ETB attach +
  as-attached exiled craft-card Layer-1a copy choice + re-equipping to choose another card +
  `Agent.choose` + replay.
- **Ore-Rich Stalactite // Cosmium Catalyst** (CR 702.167 Craft 4+ red instants/sorceries from
  graveyard): random exiled spell cast free + `Agent.choose` + replay.
- **Coercive Portal** (Will of the council): 3-player majority carnage board wipe vs. 2-player
  tie homage draw + `Agent.choose` + replay.
- **New Blood**: additional cost tap Vampire + gain control + Layer 3 creature-type text
  replacement (updating type line and printed abilities while preserving name) + `Agent.choose` +
  replay.
- **Topography Tracker**: CR 614.5 explore doubling via Map token + `Agent.choose` + replay.
- **Kopala, Warden of Waves**: opponent spell and activated-ability `{2}` tax targeting a Merfolk
  you control + replay.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def lccReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def lccReplayThreeMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfLccR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentLccR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def clearLibLccR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def isErrLccR {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def testArtifactCreature1LccR : CardDef :=
  fromOracle [
    "Clockwork Bear LCC",
    "{2}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def testArtifactCreature2LccR : CardDef :=
  fromOracle [
    "Clockwork Hound LCC",
    "{2}",
    "Artifact Creature — Construct",
    "2/1"
  ]

private def testVampireLccR : CardDef :=
  fromOracle [
    "Dusk Acolyte LCC",
    "{1}{B}",
    "Creature — Vampire",
    "2/2"
  ]

private def testPingerLccR : CardDef :=
  fromOracle [
    "Arcane Pinger LCC",
    "{2}{U}",
    "Creature — Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testKeywordBeastLccR : CardDef :=
  fromOracle [
    "Dread Angel LCC",
    "{4}{W}",
    "Creature — Angel",
    "4/4",
    "Flying, vigilance"
  ]

private def testHasteImpLccR : CardDef :=
  fromOracle [
    "Swift Imp LCC",
    "{R}",
    "Creature — Imp",
    "1/2",
    "Haste, deathtouch"
  ]

/-! ### 1. Altar of the Wretched // Wretched Bonemass: Craft (bf + gy), `*/*`, keywords, Agent.choose & replay -/

#guard
  let g0 :=
    withBlackMana
      (addToGraveyard
        (addPermanent
          (addPermanent (lccReplayMain.addMana ⟨0⟩ .colorless 2)
            altarOfTheWretched ⟨0⟩ ⟨0⟩)
          testKeywordBeastLccR ⟨0⟩ ⟨0⟩)
        testHasteImpLccR ⟨0⟩)
      ⟨0⟩ 2
  let altar := namedPermanent g0 "Altar of the Wretched"
  let angel := namedPermanent g0 "Dread Angel LCC"
  let imp := namedGraveyardCard g0 ⟨0⟩ "Swift Imp LCC"
  -- Activated abilities on Altar of the Wretched: index 0 is graveyard return, index 1 is Craft
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate altar.id 1)) ⟨0⟩ .pay
  let agentOk := (Agent.choose gAct ⟨0⟩).isSome
  let gPaid := mustApply gAct ⟨0⟩ (.choosePermanents #[angel.id, imp.id])
  let gDone := Idle.settle gPaid 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bm := namedPermanent gDone "Wretched Bonemass"
  let bmRep := namedPermanent gRep "Wretched Bonemass"
  agentOk &&
    bm.status.craftedWith.size == 2 &&
    gDone.power bm == 5 && gDone.toughness bm == 5 &&
    gDone.hasSimpleKeyword bm .flying &&
    gDone.hasSimpleKeyword bm .vigilance &&
    gDone.hasSimpleKeyword bm .haste &&
    gDone.hasSimpleKeyword bm .deathtouch &&
    !gDone.hasSimpleKeyword bm .trample &&
    bmRep.status.craftedWith.size == 2 &&
    gRep.power bmRep == 5 && gRep.toughness bmRep == 5 &&
    gRep.hasSimpleKeyword bmRep .flying && gRep.hasSimpleKeyword bmRep .deathtouch

/-! ### 2. Eye of Ojer Taq // Apex Observatory: shared-type Craft, as-enters choice, free cast, Agent.choose & replay -/

#guard
  let g0 :=
    addToHand
      (addToGraveyard
        (addToGraveyard
          (addPermanent
            (addPermanent (lccReplayMain.addMana ⟨0⟩ .colorless 6)
              eyeOfOjerTaq ⟨0⟩ ⟨0⟩)
            testArtifactCreature1LccR ⟨0⟩ ⟨0⟩)
          testArtifactCreature2LccR ⟨0⟩)
        lightningBolt ⟨0⟩)
      crawWurm ⟨0⟩
  let eye := namedPermanent g0 "Eye of Ojer Taq"
  let ac1 := namedPermanent g0 "Clockwork Bear LCC"
  let ac2 := namedGraveyardCard g0 ⟨0⟩ "Clockwork Hound LCC"
  let bolt := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  -- Index 0 is `{T}: Add one mana of any color`, index 1 is Craft
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate eye.id 1)) ⟨0⟩ .pay
  let agentCraftOk := (Agent.choose gAct ⟨0⟩).isSome
  -- Non-sharing pair (Artifact Creature + Instant) is rejected!
  let badPairRejected := isErrLccR (gAct.apply ⟨0⟩ (.choosePermanents #[ac1.id, bolt.id]))
  -- Valid sharing pair (two Artifact Creatures -> share Artifact and Creature)
  let gPaid := mustApply gAct ⟨0⟩ (.choosePermanents #[ac1.id, ac2.id])
  let gEtbChoice := passBoth gPaid
  let agentEtbOk := (Agent.choose gEtbChoice ⟨0⟩).isSome
  let creatureReplId :=
    match gEtbChoice.pending with
    | .chooseReplacement _ cs =>
      match cs.find? (fun r => r.kind == .asEntersChooseCardType .creature) with
      | some r => r
      | none => panic! "expected creature card type choice on Apex Observatory"
    | _ => panic! "expected chooseReplacement for Apex Observatory"
  let gObs := Idle.settle (mustApply gEtbChoice ⟨0⟩ (.chooseReplacement creatureReplId)) 40
  let obs := namedPermanent gObs "Apex Observatory"
  let enteredTapped := obs.status.tapped
  -- Advance to P0's next precombat main (Turn 3) so Apex Observatory untaps cleanly
  let gNextMain := skipTo (skipTo (skipTo (skipTo gObs .end 40) .precombatMain 60) .end 40) .precombatMain 60
  let obsUntapped := namedPermanent gNextMain "Apex Observatory"
  -- Activate Apex Observatory's `{T}` ability (index 0)
  let gFree := Idle.settle (mustApply gNextMain ⟨0⟩ (.activate obsUntapped.id 0)) 40
  -- Cast Craw Wurm ({4}{G}{G}) with 0 mana in pool for free!
  let wurm := handCardNamed gFree ⟨0⟩ "Craw Wurm"
  let gCast := Idle.settle (mustApply gFree ⟨0⟩ (.cast wurm.id)) 40
  let gRep := g0.replayEvents (gCast.events.extract g0.events.size gCast.events.size)
  agentCraftOk && badPairRejected && agentEtbOk && enteredTapped &&
    obs.status.chosenCardType == some .creature &&
    hasPermanentLccR gCast ⟨0⟩ "Craw Wurm" &&
    hasPermanentLccR gRep ⟨0⟩ "Craw Wurm" &&
    (namedPermanent gRep "Apex Observatory").status.chosenCardType == some .creature

/-! ### 3. Paleontologist's Pick-Axe // Dinosaur Headdress: Craft + ETB attach + copy + re-equip + Agent.choose & replay -/

#guard
  let g0 :=
    addToGraveyard
      (addToGraveyard
        (addPermanent
          (addPermanent
            (addPermanent (lccReplayMain.addMana ⟨0⟩ .colorless 7)
              paleontologistsPickAxe ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨0⟩ ⟨0⟩)
          grayOgre ⟨0⟩ ⟨0⟩)
        testKeywordBeastLccR ⟨0⟩)
      hillGiant ⟨0⟩
  let pick := namedPermanent g0 "Paleontologist's Pick-Axe"
  let angelGy := namedGraveyardCard g0 ⟨0⟩ "Dread Angel LCC"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Front abilities: Equip {1} (0), Craft (1)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate pick.id 1)) ⟨0⟩ .pay
  let gPaid := mustApply gAct ⟨0⟩ (.choosePermanents #[angelGy.id, giantGy.id])
  let gEtbTrig := passBoth gPaid
  let bears := namedPermanent gEtbTrig "Grizzly Bears"
  let gEtbTargeted := mustApply gEtbTrig ⟨0⟩ (.target (.permanent bears.id))
  let gChoose1 := passBoth gEtbTargeted
  let agentOk1 := (Agent.choose gChoose1 ⟨0⟩).isSome
  let angelExId :=
    match gChoose1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      match spec.candidates.find? (fun cid => (gChoose1.findObject? cid).any (fun o => gChoose1.name o == "Dread Angel LCC")) with
      | some cid => cid
      | none => panic! "expected Dread Angel LCC in Dinosaur Headdress candidates"
    | _ => panic! "expected chooseObjects for Dinosaur Headdress"
  let gCopied1 := Idle.settle (mustApply gChoose1 ⟨0⟩ (.choosePermanents #[angelExId])) 40
  let bearsAsAngel := gCopied1.object! bears.id
  let firstCopyOk :=
    gCopied1.name bearsAsAngel == "Dread Angel LCC" &&
    gCopied1.power bearsAsAngel == 4 && gCopied1.toughness bearsAsAngel == 4 &&
    gCopied1.hasSimpleKeyword bearsAsAngel .flying
  -- Re-equip Dinosaur Headdress ({2}, index 0) onto Gray Ogre and choose Hill Giant!
  let head := namedPermanent gCopied1 "Dinosaur Headdress"
  let ogre := namedPermanent gCopied1 "Gray Ogre"
  let gEq := mustApply (mustApply (mustApply gCopied1 ⟨0⟩ (.activate head.id 0)) ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay
  let gChoose2 := passBoth gEq
  let agentOk2 := (Agent.choose gChoose2 ⟨0⟩).isSome
  let giantExId :=
    match gChoose2.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      match spec.candidates.find? (fun cid => (gChoose2.findObject? cid).any (fun o => gChoose2.name o == "Hill Giant")) with
      | some cid => cid
      | none => panic! "expected Hill Giant in Dinosaur Headdress candidates"
    | _ => panic! "expected second chooseObjects for Dinosaur Headdress"
  let gDone := Idle.settle (mustApply gChoose2 ⟨0⟩ (.choosePermanents #[giantExId])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bearsReverted := gDone.object! bears.id
  let ogreAsGiant := gDone.object! ogre.id
  let bearsRep := gRep.object! bears.id
  let ogreRep := gRep.object! ogre.id
  agentOk1 && agentOk2 && firstCopyOk &&
    gDone.name bearsReverted == "Grizzly Bears" && gDone.power bearsReverted == 2 &&
    gDone.name ogreAsGiant == "Hill Giant" && gDone.power ogreAsGiant == 3 && gDone.toughness ogreAsGiant == 3 &&
    gRep.name bearsRep == "Grizzly Bears" && gRep.power bearsRep == 2 &&
    gRep.name ogreRep == "Hill Giant" && gRep.power ogreRep == 3

/-! ### 4. Ore-Rich Stalactite // Cosmium Catalyst: Craft 4+ red instants + random free cast & replay -/

#guard
  let g0 :=
    withRedMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addPermanent (lccReplayMain.addMana ⟨0⟩ .colorless 4)
                oreRichStalactite ⟨0⟩ ⟨0⟩)
              shock ⟨0⟩)
            shock ⟨0⟩)
          shock ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 3
  let stal := namedPermanent g0 "Ore-Rich Stalactite"
  let shocks := (g0.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && g0.name o == "Shock")).map (·.id)
  -- Front abilities: {T}: Add {R} (0), Craft (1)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate stal.id 1)) ⟨0⟩ .pay
  let agentCraftOk := (Agent.choose gAct ⟨0⟩).isSome
  let gCat := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents shocks)) 40
  let cat := namedPermanent gCat "Cosmium Catalyst"
  -- Activate Cosmium Catalyst `{1}{R}, {T}` (index 0) -> chooses random exiled card & offers free cast
  let gTap := passBoth (mustApply (mustApply gCat ⟨0⟩ (.activate cat.id 0)) ⟨0⟩ .pay)
  let agentCastOk := (Agent.choose gTap ⟨0⟩).isSome
  let castId :=
    match gTap.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => panic! "expected castDuringResolution for Cosmium Catalyst"
  let gCast := mustApply gTap ⟨0⟩ (.cast castId)
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentCraftOk && agentCastOk &&
    (gDone.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2 &&
    (gRep.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2

/-! ### 5. Coercive Portal (Will of the council): 3-player majority carnage vs. 2-player tie homage + replay -/

#guard
  -- Place Coercive Portal under P1 on Turn 1 precombatMain, advance to Turn 2 upkeep (P1's upkeep!)
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent lccReplayThreeMain coercivePortal ⟨1⟩ ⟨1⟩)
          grizzlyBears ⟨0⟩ ⟨0⟩)
        hillGiant ⟨1⟩ ⟨1⟩)
      forest ⟨0⟩ ⟨0⟩
  let gTrig := skipTo g0 .upkeep 80
  let gVote0 := mustApply (mustApply (mustApply gTrig ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨0⟩ .pass
  let agentOk1 := (Agent.choose gVote0 ⟨1⟩).isSome
  -- Mode 0 = carnage, Mode 1 = homage -> P1 (carnage), P2 (carnage), P0 (homage) -> 2-1 wipe nonlands & sacrifice Portal!
  let gVote1 := mustApply gVote0 ⟨1⟩ (.chooseMode 0)
  let agentOk2 := (Agent.choose gVote1 ⟨2⟩).isSome
  let gVote2 := mustApply gVote1 ⟨2⟩ (.chooseMode 0)
  let agentOk0 := (Agent.choose gVote2 ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gVote2 ⟨0⟩ (.chooseMode 1)) 40
  let gRep := gTrig.replayEvents (gDone.events.extract gTrig.events.size gDone.events.size)
  agentOk0 && agentOk1 && agentOk2 &&
    !hasPermanentLccR gDone ⟨1⟩ "Coercive Portal" &&
    !hasPermanentLccR gDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentLccR gDone ⟨1⟩ "Hill Giant" &&
    hasPermanentLccR gDone ⟨0⟩ "Forest" &&
    !hasPermanentLccR gRep ⟨1⟩ "Coercive Portal" &&
    !hasPermanentLccR gRep ⟨0⟩ "Grizzly Bears" &&
    hasPermanentLccR gRep ⟨0⟩ "Forest"

#guard
  let g0 :=
    addPermanent
      (addPermanent lccReplayMain coercivePortal ⟨1⟩ ⟨1⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩
  let gTrig := skipTo g0 .upkeep 80
  let handBefore := (gTrig.player ⟨1⟩).hand.size
  let gVote0 := mustApply (mustApply gTrig ⟨1⟩ .pass) ⟨0⟩ .pass
  -- 1 carnage (0) vs 1 homage (1) -> tie -> controller (P1) draws a card, permanents survive!
  let gVote1 := mustApply gVote0 ⟨1⟩ (.chooseMode 0)
  let gDone := Idle.settle (mustApply gVote1 ⟨0⟩ (.chooseMode 1)) 40
  let gRep := gTrig.replayEvents (gDone.events.extract gTrig.events.size gDone.events.size)
  (gDone.player ⟨1⟩).hand.size == handBefore + 1 &&
    (gRep.player ⟨1⟩).hand.size == handBefore + 1 &&
    hasPermanentLccR gRep ⟨1⟩ "Coercive Portal" &&
    hasPermanentLccR gRep ⟨0⟩ "Grizzly Bears"

/-! ### 6. New Blood: tap Vampire + gain control + Layer 3 text change + Agent.choose & replay -/

#guard
  let g0 :=
    withBlackMana
      (addToHand
        (addPermanent
          (addPermanent (lccReplayMain.addMana ⟨0⟩ .colorless 2)
            testVampireLccR ⟨0⟩ ⟨0⟩)
          merfolkMistbinder ⟨1⟩ ⟨1⟩)
        newBlood ⟨0⟩)
      ⟨0⟩ 2
  let vamp := namedPermanent g0 "Dusk Acolyte LCC"
  let mist := namedPermanent g0 "Merfolk Mistbinder"
  let nb := handCardNamed g0 ⟨0⟩ "New Blood"
  let gProp := proposeTargeted g0 ⟨0⟩ nb.id (.permanent mist.id)
  let gTap := mustApply (mustApply gProp ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[vamp.id])
  let gChoice := passBoth gTap
  let agentOk := (Agent.choose gChoice ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseName "Merfolk")) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let mistAfter := gDone.object! mist.id
  let vampAfter := gDone.object! vamp.id
  let mistRep := gRep.object! mist.id
  let vampRep := gRep.object! vamp.id
  -- Mistbinder is now controlled by P0, still named "Merfolk Mistbinder", has subtype Vampire (not Merfolk),
  -- and buffs P0's other Vampire (Dusk Acolyte LCC: 2/2 -> 3/3)!
  agentOk &&
    gDone.controllerOf mistAfter == some ⟨0⟩ &&
    gDone.name mistAfter == "Merfolk Mistbinder" &&
    (gDone.subtypes mistAfter).contains .vampire &&
    !(gDone.subtypes mistAfter).contains .merfolk &&
    gDone.power vampAfter == 3 && gDone.toughness vampAfter == 3 &&
    gRep.controllerOf mistRep == some ⟨0⟩ &&
    (gRep.subtypes mistRep).contains .vampire &&
    gRep.power vampRep == 3

/-! ### 7. Topography Tracker: CR 614.5 explore doubling via Map token + Agent.choose & replay -/

#guard
  let gBase := clearLibLccR lccReplayMain ⟨0⟩
  let gLib := addToLibraryTop (addToLibraryTop gBase shock ⟨0⟩) lightningBolt ⟨0⟩
  let g0 :=
    withGreenMana
      (addToHand (addPermanent (gLib.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨0⟩ ⟨0⟩)
        topographyTracker ⟨0⟩)
      ⟨0⟩ 1
  let tt := handCardNamed g0 ⟨0⟩ "Topography Tracker"
  let gWithMap := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tt.id)) ⟨0⟩ .pay) 40
  let mapTok := namedPermanent gWithMap "Map"
  let bears := namedPermanent gWithMap "Grizzly Bears"
  -- Activate Map token (`{1}, {T}, Sacrifice: Target creature you control explores`, index 0)
  let gExp1 := passBoth (mustApply (mustApply (mustApply gWithMap ⟨0⟩ (.activate mapTok.id 0))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay)
  let agentOk1 := (Agent.choose gExp1 ⟨0⟩).isSome
  -- First explore: decline putting Lightning Bolt into graveyard (keep on top), +1/+1 counter #1
  let gExp2 := mustApply gExp1 ⟨0⟩ .decline
  let agentOk2 := (Agent.choose gExp2 ⟨0⟩).isSome
  -- Second explore: put Lightning Bolt into graveyard, +1/+1 counter #2
  let gDone := Idle.settle (mustApply gExp2 ⟨0⟩ .accept) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bearsDone := gDone.object! bears.id
  let bearsRep := gRep.object! bears.id
  agentOk1 && agentOk2 &&
    bearsDone.status.counterCount .plusOnePlusOne == 2 &&
    bearsRep.status.counterCount .plusOnePlusOne == 2 &&
    gDone.power bearsDone == 4 && gRep.power bearsRep == 4

/-! ### 8. Kopala, Warden of Waves: spell and activated-ability tax + replay -/

#guard
  let g0 :=
    readyBfLccR
      (withRedMana
        (addToHand
          (addPermanent
            (addPermanent lccReplayMain kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
            testPingerLccR ⟨1⟩ ⟨1⟩)
          lightningBolt ⟨1⟩)
        ⟨1⟩ 1)
  -- Pass priority so P1 can cast instant Lightning Bolt targeting Kopala with only {R}
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let kopala := namedPermanent gP1 "Kopala, Warden of Waves"
  let bolt := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gPropSpell := proposeTargeted gP1 ⟨1⟩ bolt.id (.permanent kopala.id)
  -- Under CR 734.1, attempting to pay without {2} for Kopala's tax reverses the casting back to hand!
  let gSpellRev := mustApply gPropSpell ⟨1⟩ .pay
  let spellTaxBlocked := gSpellRev.stack.isEmpty && (gSpellRev.handObjects ⟨1⟩).any (fun o => gSpellRev.name o == "Lightning Bolt")
  -- With {2} more mana, P1 can pay {2}{R} and kill Kopala!
  let gP1Rich := gP1.addMana ⟨1⟩ .colorless 2
  let gSpellPaid := Idle.settle (mustApply (proposeTargeted gP1Rich ⟨1⟩ bolt.id (.permanent kopala.id)) ⟨1⟩ .pay) 40
  let gRepSpell := gP1Rich.replayEvents (gSpellPaid.events.extract gP1Rich.events.size gSpellPaid.events.size)
  -- Activated ability tax: P1's Arcane Pinger targeting Kopala requires {2} (without it, reverses under CR 734.1!)
  let pinger := namedPermanent gP1 "Arcane Pinger LCC"
  let gPropAct := mustApply (mustApply gP1 ⟨1⟩ (.activate pinger.id 0)) ⟨1⟩ (.target (.permanent kopala.id))
  let gActRev := mustApply gPropAct ⟨1⟩ .pay
  let actTaxBlocked := gActRev.stack.isEmpty && !(gActRev.object! pinger.id).status.tapped
  let gActPaid := Idle.settle (mustApply (mustApply (mustApply gP1Rich ⟨1⟩ (.activate pinger.id 0))
    ⟨1⟩ (.target (.permanent kopala.id))) ⟨1⟩ .pay) 40
  let gRepAct := gP1Rich.replayEvents (gActPaid.events.extract gP1Rich.events.size gActPaid.events.size)
  spellTaxBlocked && actTaxBlocked &&
    !hasPermanentLccR gSpellPaid ⟨0⟩ "Kopala, Warden of Waves" &&
    !hasPermanentLccR gRepSpell ⟨0⟩ "Kopala, Warden of Waves" &&
    (gActPaid.object! kopala.id).status.damage == 1 &&
    (gRepAct.object! kopala.id).status.damage == 1

/-! ### 9. Agent target-tax loop prevention with Kopala (activated ability & spell) -/

private def testCreatureOnlyBurnLccR : CardDef :=
  fromOracle [
    "Flame Slash LCC",
    "{R}",
    "Instant",
    "This spell deals 2 damage to target creature."
  ]

#guard
  -- Case A: Agent has 0 mana and a creature pinger, opponent's only creature is Kopala.
  -- Agent must pass instead of looping activate -> target Kopala -> fail pay -> reverse!
  let g0 :=
    readyBfLccR
      (addPermanent
        (addPermanent (emptyHand lccReplayMain ⟨1⟩) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
        testPingerLccR ⟨1⟩ ⟨1⟩)
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let caseAPass := match Agent.choose gP1 ⟨1⟩ with | some .pass => true | _ => false
  -- Case B: Agent has 0 mana and a creature pinger, opponent controls BOTH Kopala AND Grizzly Bears.
  -- Agent activates pinger and targets affordable Grizzly Bears (skipping unaffordable Kopala) without looping!
  let g0b :=
    readyBfLccR
      (addPermanent
        (addPermanent
          (addPermanent (emptyHand lccReplayMain ⟨1⟩) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
          grizzlyBears ⟨0⟩ ⟨0⟩)
        testPingerLccR ⟨1⟩ ⟨1⟩)
  let gP1b := mustApply g0b ⟨0⟩ .pass
  let rec stepAgent (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.actor with
      | some ⟨1⟩ =>
        match Agent.choose g ⟨1⟩ with
        | some .pass => g
        | some a =>
          match g.apply ⟨1⟩ a with
          | .ok g' => stepAgent g' n
          | .error _ => g
        | none => g
      | _ => g
  let gAfterAgentB := Idle.settle (stepAgent gP1b 12) 40
  let kopB := namedPermanent gAfterAgentB "Kopala, Warden of Waves"
  let bearsB := namedPermanent gAfterAgentB "Grizzly Bears"
  let caseBOk := kopB.status.damage == 0 && bearsB.status.damage == 1
  -- Case C: Agent has only {R} and a creature-only instant, opponent's only creature is Kopala.
  -- Agent must pass instead of looping cast -> target Kopala -> fail pay -> reverse!
  let g0c :=
    withRedMana
      (addToHand
        (addPermanent (emptyHand lccReplayMain ⟨1⟩) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
        testCreatureOnlyBurnLccR ⟨1⟩)
      ⟨1⟩ 1
  let gP1c := mustApply g0c ⟨0⟩ .pass
  let caseCPass := match Agent.choose gP1c ⟨1⟩ with | some .pass => true | _ => false
  caseAPass && caseBOk && caseCPass

end Mtg.Engine.Tests
