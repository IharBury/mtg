import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.JurassicWorldCollection
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Jurassic World Collection (REX) gameplay, replay determinism, and agent tests

Exercises *Jurassic World Collection* (REX) signature mechanics and cards
end-to-end in live `Game` instances, verifying `Game.replayEvents` determinism
and `Agent.choose` safety:
- **Indominus Rex, Alpha**: `Game.replayEvents` determinism across as-enters
  creature discard, keyword-counter grants, and ETB draw, plus `Agent.choose`
  safety on `.entersDiscardingForKeywordCounters`.
- **Blue, Loyal Raptor & Owen Grady, Raptor Trainer**: `Game.replayEvents`
  determinism across Owen's keyword counter activation and Blue's
  `entersWithEachCounterKindOf` replacement.
- **Ian Malcolm, Chaotician**: `Game.replayEvents` determinism across second-draw
  linked exile and opponent off-color cast from exile.
- **Swooping Pteranodon**: `Game.replayEvents` determinism across ETB steal and
  next-end-step land-damage delayed trigger (`ObjectExpr.outerTarget`).
- **Henry Wu, InGen Geneticist**: `Game.replayEvents` determinism across granted
  exploit, LKI battlefield power check, draw, and Treasure creation.
- **Ellie and Alan, Paleontologists**: `Game.replayEvents` determinism across
  graveyard-exile cost and Discover X equal to exiled card's mana value.
- **Dino DNA**: `Game.replayEvents` determinism across Imprint and 6/6 green
  Dinosaur token copy stripping Artifact card type.
- **Welcome to . . . // Jurassic Park**: `Game.replayEvents` determinism across
  Chapters I–III, Wall destruction, and transformation to Jurassic Park.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def rexReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfRexR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermRexR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermRexR (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def clearLibRexR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def addExiledByRexR (g : Game) (card : CardDef) (owner : PlayerId) (srcId : ObjectId) : Game × GameObject :=
  let (g1, obj) := g.allocObject card owner .exile none
  let obj' := { obj with exiledBy := some srcId }
  let objs := g1.objects.map fun o => if o.id == obj.id then obj' else o
  ({ g1 with objects := objs, stateIndex := g1.stateIndex.rebuildObjects objs }, obj')

private def replayMatchesRex (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    (r.player ⟨0⟩).life == (gFinal.player ⟨0⟩).life &&
    (r.player ⟨1⟩).life == (gFinal.player ⟨1⟩).life &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def testFlyTrampleRexR : CardDef :=
  fromOracle [
    "Sky Beast REXR",
    "{3}{G}",
    "Creature — Beast",
    "3/3",
    "Flying, trample"
  ]

private def testDinoRexR : CardDef :=
  fromOracle [
    "Park Raptor REXR",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3"
  ]

private def testHumanRexR : CardDef :=
  fromOracle [
    "Lab Tech REXR",
    "{1}{W}",
    "Creature — Human",
    "2/2"
  ]

private def testArtCreatureRexR : CardDef :=
  fromOracle [
    "Bio Golem REXR",
    "{2}",
    "Artifact Creature — Golem",
    "2/2",
    "When this creature enters, you gain 2 life."
  ]

private def testFenceArtRexR : CardDef :=
  fromOracle [
    "Electric Fence REXR",
    "{2}",
    "Artifact"
  ]

private def testBlueSorceryRexR : CardDef :=
  fromOracle [
    "Chaos Note REXR",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

/-! ### Indominus Rex, Alpha: replay determinism + Agent.choose safety -/

#guard
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand (addToHand (rexReplayMain.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩) testFlyTrampleRexR ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 2
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let beast := handCardNamed g0 ⟨0⟩ "Sky Beast REXR"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let agentOk :=
    match Agent.choose g1 ⟨0⟩ with
    | some act => (g1.apply ⟨0⟩ act).isOk
    | none => false
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[beast.id])
  let g3 :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ _ => mustApply g2 ⟨0⟩ .decline
    | _ => g2
  let gDone := Idle.settle g3 40
  let p := namedPermanent gDone "Indominus Rex, Alpha"
  agentOk &&
    p.status.counterCount .flying == 1 && p.status.counterCount .trample == 1 &&
    (gDone.player ⟨0⟩).hand.size == 2 &&
    replayMatchesRex g0 gDone

#guard
  -- Indominus Rex, Alpha + Library of Leng (CR 701.9c): replay determinism across
  -- paused discard-to-library-top replacement -> 0 counters, 0 draws.
  let g0 := addPermanent rexReplayMain libraryOfLeng ⟨0⟩ ⟨0⟩
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩) testFlyTrampleRexR ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 2
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let beast := handCardNamed g0 ⟨0⟩ "Sky Beast REXR"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[beast.id])
  let g3 :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun r => r.kind == .discardToLibraryTop) with
      | some rid => mustApply g2 ⟨0⟩ (.chooseReplacement rid)
      | none => g2
    | _ => g2
  let gDone := Idle.settle g3 40
  let p := namedPermanent gDone "Indominus Rex, Alpha"
  p.status.counterCount .flying == 0 && p.status.counterCount .trample == 0 &&
    (gDone.player ⟨0⟩).hand.isEmpty &&
    replayMatchesRex g0 gDone

/-! ### Blue, Loyal Raptor & Owen Grady: replay determinism -/

#guard
  let g0 := readyBfRexR (addPermanent (addPermanent rexReplayMain blueLoyalRaptor ⟨0⟩ ⟨0⟩) owenGradyRaptorTrainer ⟨0⟩ ⟨0⟩)
  let blue := namedPermanent g0 "Blue, Loyal Raptor"
  let g0 := g0.addCounters blue .plusOnePlusOne 2
  let owen := namedPermanent g0 "Owen Grady, Raptor Trainer"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate owen.id 0)) ⟨0⟩ (.target (.permanent blue.id)))
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.counterModify _ kinds _)) =>
      let idx := (kinds.findIdx? (· == CounterKind.haste)).getD 3
      Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode idx)) 20
    | _ => Idle.settle g1 20
  let g3 := withGreenMana (addToHand (g2.addMana ⟨0⟩ .colorless 2) testDinoRexR ⟨0⟩) ⟨0⟩ 1
  let d := handCardNamed g3 ⟨0⟩ "Park Raptor REXR"
  let gDone := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast d.id)) ⟨0⟩ .pay) 30
  let dino := namedPermanent gDone "Park Raptor REXR"
  dino.status.counterCount .plusOnePlusOne == 1 && dino.status.counterCount .haste == 1 &&
    replayMatchesRex g0 gDone

/-! ### Ian Malcolm, Chaotician: replay determinism -/

#guard
  let g0 := addPermanent (clearLibRexR rexReplayMain ⟨0⟩) ianMalcolmChaotician ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 testBlueSorceryRexR ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let g1 := Idle.settle (((g0.drawOneCard ⟨0⟩).drawOneCard ⟨0⟩).receivePriority ⟨0⟩) 30
  let ian := namedPermanent g1 "Ian Malcolm, Chaotician"
  let (g1, oppCard) := addExiledByRexR g1 testBlueSorceryRexR ⟨1⟩ ian.id
  let g2 := withRedMana (addToLibraryTop g1 mountain ⟨0⟩) ⟨0⟩ 2
  let handBefore := (g2.player ⟨0⟩).hand.size
  let gDone := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast oppCard.id)) ⟨0⟩ .pay) 30
  (gDone.player ⟨0⟩).hand.size == handBefore + 1 && replayMatchesRex g2 gDone

/-! ### Swooping Pteranodon: replay determinism across delayed end-step trigger -/

#guard
  let g0 := addPermanent (addPermanent rexReplayMain grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) swoopingPteranodon ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let ptero := handCardNamed g0 ⟨0⟩ "Swooping Pteranodon"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ptero.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent oppBear.id))) 30
  let gEnd := skipToPending g2 (.chooseTargets ⟨0⟩) 40
  let mtn := namedPermanent gEnd "Mountain"
  let gDone := Idle.settle (mustApply gEnd ⟨0⟩ (.target (.permanent mtn.id))) 30
  !onBattlefield gDone "Grizzly Bears" && replayMatchesRex g0 gDone

/-! ### Henry Wu, InGen Geneticist: replay determinism across exploit + Treasure -/

#guard
  let g0 := addPermanent (addPermanent rexReplayMain henryWuInGenGeneticist ⟨0⟩ ⟨0⟩) testDinoRexR ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) testHumanRexR ⟨0⟩) ⟨0⟩ 1
  let dino := namedPermanent g0 "Park Raptor REXR"
  let tech := handCardNamed g0 ⟨0⟩ "Lab Tech REXR"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tech.id)) ⟨0⟩ .pay))
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[dino.id])) 40
  (gDone.player ⟨0⟩).hand.size == 1 && countPermRexR gDone ⟨0⟩ "Treasure" == 1 &&
    replayMatchesRex g0 gDone

/-! ### Ellie and Alan, Paleontologists: replay determinism across Discover X -/

#guard
  let g0 := clearLibRexR (readyBfRexR (addPermanent rexReplayMain ellieAndAlanPaleontologists ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToGraveyard g0 testDinoRexR ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) forest ⟨0⟩
  let ea := namedPermanent g0 "Ellie and Alan, Paleontologists"
  let dinoGy := namedGraveyardCard g0 ⟨0⟩ "Park Raptor REXR"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ea.id 0)) ⟨0⟩ (.choosePermanents #[dinoGy.id])) 50
  hasPermRexR gDone ⟨0⟩ "Grizzly Bears" && replayMatchesRex g0 gDone

/-! ### Dino DNA: replay determinism across Imprint + token copy -/

#guard
  let g0 := readyBfRexR (addPermanent (addToGraveyard rexReplayMain testArtCreatureRexR ⟨0⟩) dinoDna ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 7
  let dna := namedPermanent g0 "Dino DNA"
  let golemGy := namedGraveyardCard g0 ⟨0⟩ "Bio Golem REXR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate dna.id 0)) ⟨0⟩ (.target (.card golemGy.id))) ⟨0⟩ .pay) 30
  let exiledGolem := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Bio Golem REXR")).get!
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate dna.id 1)) ⟨0⟩ (.target (.card exiledGolem.id))) ⟨0⟩ .pay) 40
  let tok := namedPermanent gDone "Bio Golem REXR"
  !gDone.isArtifact tok && (gDone.player ⟨0⟩).life == 22 && replayMatchesRex g0 gDone

/-! ### Welcome to . . . // Jurassic Park: replay determinism across Saga transform -/

#guard
  let g0 := addPermanent rexReplayMain testFenceArtRexR ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) welcomeTo ⟨0⟩) ⟨0⟩ 2
  let wt := handCardNamed g0 ⟨0⟩ "Welcome to . . ."
  let fence := namedPermanent g0 "Electric Fence REXR"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wt.id)) ⟨0⟩ .pay)
  let gCh1 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent fence.id))) 30
  let gCh2 := Idle.addSagaLore gCh1 "Welcome to . . ."
  let gDone := Idle.addSagaLore gCh2 "Welcome to . . ."
  !onBattlefield gDone "Electric Fence REXR" &&
    hasPermRexR gDone ⟨0⟩ "Jurassic Park" &&
    replayMatchesRex g0 gDone

/-! ### Welcome to . . .: chapter III renders plural subtype head (`Destroy all Walls.`) -/

#guard
  let rendered := renderFullOracle welcomeTo
  (rendered.splitOn "III — Destroy all Walls.").length > 1 &&
    (rendered.splitOn "Destroy all Wall.").length == 1

end Mtg.Engine.Tests
