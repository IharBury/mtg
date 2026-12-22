import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Lost Caverns of Ixalan (LCI) gameplay, replay determinism, and agent tests

Exercises *The Lost Caverns of Ixalan* (LCI) signature mechanics end-to-end in live `Game`
instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Ojer Axonil, Deepest Might // Temple of Power**: red noncombat damage floor + `Agent.choose`
  + replay determinism.
- **The Enigma Jewel // Locus of Enlightenment**: Craft 4 nonlands with activated abilities,
  copied once-each-turn abilities + non-mana ability copy trigger + replay.
- **Throne of the Grim Captain // The Grim Captain**: Craft with Dinosaur, Merfolk, Pirate,
  Vampire (distinct Changeling slot check) + `Agent.choose` + replay.
- **Market Gnome**: Craft-exile trigger resolving above craft ability + replay.
- **Tarrian's Journal // The Tomb of Aclazotz**: Graveyard cast gaining Vampire subtype on stack
  and battlefield + finality counter + `Agent.choose` + replay.
- **Twists and Turns + Nicanzil, Current Conductor + Jadelight Spelunker**: Scry-before-explore
  replacement + multi-explore + land/nonland explore triggers + `Agent.choose` + replay.
- **Tishana's Tidebinder**: Flash ETB countering activated ability & stripping source abilities +
  replay.
- **The Millennium Calendar**: 1,000-counter state trigger + replay.
- **Fabrication Foundry**: Exact total MV X exile + graveyard artifact return + replay.
- **Unstable Glyphbridge**: Per-player power ≤ 2 keep/destroy-rest + `Agent.choose` + replay.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def lciReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfLciR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentLciR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def clearLibLciR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def replayMatchesLci (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    (r.player ⟨0⟩).life == (gFinal.player ⟨0⟩).life &&
    (r.player ⟨1⟩).life == (gFinal.player ⟨1⟩).life &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentStepLci (g : Game) (steps : Nat) : Game × Bool :=
  let rec go (cur : Game) : Nat → Game × Bool
    | 0 => (cur, true)
    | n + 1 =>
      if cur.over then (cur, true)
      else
        match cur.actor with
        | none => (cur, true)
        | some p =>
          match Agent.choose cur p with
          | none => (cur, true)
          | some a =>
            match cur.apply p a with
            | .ok nxt => go nxt n
            | .error _ => (cur, false)
  go g steps

private def testDinoLciR : CardDef :=
  fromOracle [
    "Crest Dino LCIR",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3"
  ]

private def testMerfolkLciR : CardDef :=
  fromOracle [
    "Reef Folk LCIR",
    "{1}{U}",
    "Creature — Merfolk",
    "2/1"
  ]

private def testPirateLciR : CardDef :=
  fromOracle [
    "Deck Raider LCIR",
    "{1}{R}",
    "Creature — Human Pirate",
    "2/1"
  ]

private def testChangelingLciR : CardDef :=
  fromOracle [
    "Form Mimic LCIR",
    "{1}{U}",
    "Creature — Shapeshifter",
    "2/2",
    "Changeling"
  ]

private def testPingArtLciR : CardDef :=
  fromOracle [
    "Zap Rod LCIR",
    "{1}",
    "Artifact",
    "{1}: This artifact deals 1 damage to any target."
  ]

private def testGainArtLciR : CardDef :=
  fromOracle [
    "Heal Cup LCIR",
    "{2}",
    "Artifact",
    "{1}: You gain 2 life."
  ]

private def testDrawArtLciR : CardDef :=
  fromOracle [
    "Scroll Box LCIR",
    "{3}",
    "Artifact",
    "{1}: Draw a card."
  ]

private def testArt1LciR : CardDef :=
  fromOracle [
    "Cog One LCIR",
    "{1}",
    "Artifact"
  ]

private def testArt2LciR : CardDef :=
  fromOracle [
    "Cog Two LCIR",
    "{2}",
    "Artifact"
  ]

private def testArt3LciR : CardDef :=
  fromOracle [
    "Cog Three LCIR",
    "{3}",
    "Artifact"
  ]

private def testBig55LciR : CardDef :=
  fromOracle [
    "Colossus LCIR",
    "{4}{G}",
    "Creature — Beast",
    "5/5"
  ]

/-! ### 1. Ojer Axonil: damage replacement, Agent.choose & replay -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent lciReplayMain ojerAxonilDeepestMight ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gFinal := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let (gAgent, agentOk) := agentStepLci g0 12
  (gFinal.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    replayMatchesLci g0 gFinal &&
    agentOk && replayMatchesLci g0 gAgent

/-! ### 2. Throne of the Grim Captain & The Enigma Jewel // Locus of Enlightenment: Craft + replay + Agent -/

#guard
  let g0 :=
    addToGraveyard
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 4) throneOfTheGrimCaptain ⟨0⟩ ⟨0⟩)
            testDinoLciR ⟨0⟩)
          testMerfolkLciR ⟨0⟩)
        testPirateLciR ⟨0⟩)
      testChangelingLciR ⟨0⟩
  let throne := namedPermanent g0 "Throne of the Grim Captain"
  let gyIds := (g0.player ⟨0⟩).graveyard
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate throne.id 1)) ⟨0⟩ .pay
  let gFinal := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents gyIds)) 40
  let (gAgent, agentOk) := agentStepLci g0 16
  hasPermanentLciR gFinal ⟨0⟩ "The Grim Captain" &&
    replayMatchesLci g0 gFinal &&
    agentOk && replayMatchesLci g0 gAgent

#guard
  let g0 :=
    withBlueMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 10) theEnigmaJewel ⟨0⟩ ⟨0⟩)
              testPingArtLciR ⟨0⟩)
            testPingArtLciR ⟨0⟩)
          testGainArtLciR ⟨0⟩)
        testDrawArtLciR ⟨0⟩)
      ⟨0⟩ 1
  let jewel := namedPermanent g0 "The Enigma Jewel"
  let gyIds := (g0.player ⟨0⟩).graveyard
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jewel.id 1)) ⟨0⟩ .pay
  let gCraft := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents gyIds)) 40
  let locus := namedPermanent gCraft "Locus of Enlightenment"
  let pingIdx := ((gCraft.activatedAbilitiesOf locus).findIdx? fun ab =>
    !ab.isManaAbility && ab.effect.targets.slots.size == 1).get!
  let gFinal := Idle.settle
    (mustApply (mustApply (mustApply gCraft ⟨0⟩ (.activate locus.id pingIdx))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  hasPermanentLciR gFinal ⟨0⟩ "Locus of Enlightenment" &&
    (gFinal.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2 &&
    replayMatchesLci g0 gFinal

/-! ### 3. Market Gnome + Jade Seedstones // Jadeheart Attendant: craft-exile trigger + replay -/

#guard
  let g0 :=
    withGreenMana
      (addPermanent
        (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 5) jadeSeedstones ⟨0⟩ ⟨0⟩)
        marketGnome ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 2
  let seeds := namedPermanent g0 "Jade Seedstones"
  let gnome := namedPermanent g0 "Market Gnome"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate seeds.id 0)) ⟨0⟩ .pay
  let gFinal := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[gnome.id])) 40
  hasPermanentLciR gFinal ⟨0⟩ "Jadeheart Attendant" &&
    (gFinal.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 2 &&
    replayMatchesLci g0 gFinal

/-! ### 4. Tarrian's Journal // The Tomb of Aclazotz: graveyard cast Vampire + finality + replay -/

#guard
  let g0 :=
    withGreenMana
      (addToGraveyard
        (readyBfLciR (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 1) tarriansJournal ⟨0⟩ ⟨0⟩))
        grizzlyBears ⟨0⟩)
      ⟨0⟩ 1
  let jId := (namedPermanent g0 "Tarrian's Journal").id
  let gTomb := g0.transformPermanent ⟨0⟩ (some jId)
  let tomb := namedPermanent gTomb "The Tomb of Aclazotz"
  let gAct := Idle.settle (mustApply gTomb ⟨0⟩ (.activate tomb.id 1)) 40
  let gyBears := (gAct.player ⟨0⟩).graveyard[0]!
  let gFinal := Idle.settle (mustApply (mustApply gAct ⟨0⟩ (.cast gyBears)) ⟨0⟩ .pay) 40
  let bfBears := namedPermanent gFinal "Grizzly Bears"
  let (gAgent, agentOk) := agentStepLci gTomb 16
  gFinal.hasSubtype bfBears .vampire &&
    bfBears.status.counterCount .finality == 1 &&
    replayMatchesLci gTomb gFinal &&
    agentOk && replayMatchesLci gTomb gAgent

/-! ### 5. Twists and Turns + Nicanzil + Jadelight Spelunker: explore replacement + replay + Agent -/

#guard
  let g0 :=
    withGreenMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand
            (addToHand
              (addPermanent
                (addPermanent (clearLibLciR (lciReplayMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩) twistsAndTurns ⟨0⟩ ⟨0⟩)
                nicanzilCurrentConductor ⟨0⟩ ⟨0⟩)
              jadelightSpelunker ⟨0⟩)
            plains ⟨0⟩)
          shock ⟨0⟩)
        forest ⟨0⟩)
      ⟨0⟩ 1
  let sp := handCardNamed g0 ⟨0⟩ "Jadelight Spelunker"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let (gFinal, agentOk) := agentStepLci gCast 30
  hasPermanentLciR gFinal ⟨0⟩ "Jadelight Spelunker" &&
    agentOk && replayMatchesLci g0 gFinal

/-! ### 6. Fabrication Foundry + Unstable Glyphbridge + Tishana's Tidebinder + Millennium Calendar: replay + Agent -/

#guard
  let g0 :=
    withWhiteMana
      (addToGraveyard
        (readyBfLciR
          (addPermanent
            (addPermanent
              (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 2) fabricationFoundry ⟨0⟩ ⟨0⟩)
              testArt1LciR ⟨0⟩ ⟨0⟩)
            testArt2LciR ⟨0⟩ ⟨0⟩))
        testArt3LciR ⟨0⟩)
      ⟨0⟩ 1
  let foundry := namedPermanent g0 "Fabrication Foundry"
  let c1 := namedPermanent g0 "Cog One LCIR"
  let c2 := namedPermanent g0 "Cog Two LCIR"
  let c3Gy := (g0.player ⟨0⟩).graveyard[0]!
  let gAct := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate foundry.id 1))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.card c3Gy))) ⟨0⟩ .pay
  let gFinal := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[c1.id, c2.id])) 40
  hasPermanentLciR gFinal ⟨0⟩ "Cog Three LCIR" && replayMatchesLci g0 gFinal

#guard
  let g0 :=
    withWhiteMana
      (addToHand
        (addPermanent
          (addPermanent
            (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨0⟩ ⟨0⟩)
            testBig55LciR ⟨1⟩ ⟨1⟩)
          testMerfolkLciR ⟨1⟩ ⟨1⟩)
        unstableGlyphbridge ⟨0⟩)
      ⟨0⟩ 2
  let bridge := handCardNamed g0 ⟨0⟩ "Unstable Glyphbridge"
  let gFinal := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bridge.id)) ⟨0⟩ .pay) 40
  let (gAgent, agentOk) := agentStepLci g0 16
  !hasPermanentLciR gFinal ⟨1⟩ "Colossus LCIR" &&
    hasPermanentLciR gFinal ⟨0⟩ "Grizzly Bears" &&
    replayMatchesLci g0 gFinal &&
    agentOk && replayMatchesLci g0 gAgent

#guard
  let g0 :=
    withBlueMana
      (addToHand
        (readyBfLciR
          (addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 3) testPingArtLciR ⟨1⟩ ⟨1⟩))
        tishanasTidebinder ⟨0⟩)
      ⟨0⟩ 1
  let g0 := g0.addMana ⟨1⟩ .colorless 1
  let rod := namedPermanent g0 "Zap Rod LCIR"
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let gAct := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.activate rod.id 0))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gP0 := mustApply gAct ⟨1⟩ .pass
  let tb := handCardNamed gP0 ⟨0⟩ "Tishana's Tidebinder"
  let gEtb := passBoth (mustApply (mustApply gP0 ⟨0⟩ (.cast tb.id)) ⟨0⟩ .pay)
  let rodAbId := gEtb.stack[0]!.objectId
  let gFinal := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.card rodAbId))) 40
  (gFinal.activatedAbilitiesOf (namedPermanent gFinal "Zap Rod LCIR")).isEmpty &&
    replayMatchesLci g0 gFinal

#guard
  let g0 := addPermanent (lciReplayMain.addMana ⟨0⟩ .colorless 2) theMillenniumCalendar ⟨0⟩ ⟨0⟩
  let cal0 := namedPermanent g0 "The Millennium Calendar"
  let g500 := g0.putCountersCore cal0.id .time 500
  let cal500 := namedPermanent g500 "The Millennium Calendar"
  let gFinal := Idle.settle (mustApply (mustApply g500 ⟨0⟩ (.activate cal500.id 0)) ⟨0⟩ .pay) 40
  gFinal.over && (gFinal.player ⟨1⟩).life ≤ 0 && replayMatchesLci g500 gFinal

end Mtg.Engine.Tests
