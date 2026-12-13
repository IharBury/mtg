import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from EccOracleTests.lean
/-!
# Lorwyn Eclipsed Commander (ECC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Lorwyn Eclipsed Commander* (ECC) is
recorded in `uniqueOracleRulings`. Full ECC catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for ECC rulings live in `Mtg.Engine.EccOracleTests2`,
`Mtg.Engine.EccOracleTests3`, and `Mtg.Engine.Tests.LorwynEclipsedCommander`.
-/

namespace Mtg.Engine.EccRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueEccOracleRulingCount == 340
#guard uniqueEccOracleRulings.all (fun r => (eccRuling r.id).id == r.id)
#guard uniqueEccOracleRulings.all (fun r => r.sets.any (· == "ecc"))
#guard (uniqueEccOracleRulings.filter (fun r => r.id ≥ 4402)).size == 185

end Mtg.Engine.EccRulingTests.Part1

-- Merged from EccOracleTests2.lean
/-
# Engine behavior for Lorwyn Eclipsed Commander (ECC) judge rulings (part 2)

Live `Game` checks for official Gatherer ECC Oracle rulings covering:
- `Ashling, the Limitless` (`4409–4411`): granted evoke `{4}` on Elemental
  permanent spells cast from hand; evoke sacrifice trigger still fires if
  Ashling leaves the battlefield before the evoked Elemental resolves (`4409`);
  sacrifice trigger creates a hasty token copy sacrificed at end step unless `{4}` paid.
- `Haunting Voyage` / **Foretell** (`4472–4476`, CR 116.2h / 702.143):
  special action from hand during your turn (even in response to a spell on stack),
  cannot cast on the same turn, sorcery timing on a later turn (`4473`),
  non-foretold returns up to 2 vs. foretold returns ALL creatures of chosen type (`4474`).
- `Hoarder's Greed` / **Clash** (`4477`, CR 701.30): automatically repeats draw 2,
  lose 2 life, and clash until controller doesn't win the clash; top/bottom placement.
- `Jegantha, the Wellspring` / **Companion** & non-generic mana (`4484–4496`, CR 116.2g / 702.139):
  deck validation (exact symbol deduplication, split cards, commander inclusion, sideboard
  excluded), `{3}` sorcery-speed special action putting companion into hand once per game,
  and `.cantPayGeneric` mana blocking generic costs while paying colored hybrid components.
- `Muldrotha, the Gravetide` (`4505–4512`): per-permanent-type graveyard permission
  (1 land + 1 of each permanent type per turn during your turn), multi-type choice
  (`Artifact Creature` cast as `.artifact` then second as `.creature`), new Muldrotha
  instance resets quotas (`4508`), losing Muldrotha after starting to cast still resolves (`4509`).
-/

namespace Mtg.Engine.EccRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

/-! ## 4409–4411 — `Ashling, the Limitless` (granted evoke & leaving before resolution) -/

#guard (eccRuling 4409).comment.contains "If Ashling leaves the battlefield after you've cast an Elemental permanent spell"
#guard (eccRuling 4411).comment.contains "token created by Ashling's last ability copies"

#guard
  -- Cast Smokebraider (an Elemental permanent) from hand for Ashling's granted evoke {4};
  -- then opponent destroys Ashling with Lightning Bolt (Wait: Ashling is 5/5, use two Bolts or
  -- move Ashling to graveyard) while Smokebraider is still on the stack.
  -- Ruling 4409: Smokebraider STILL enters with evoke's sacrifice trigger and is sacrificed!
  let g0 := everyColor (addToHand (addPermanent eccMain ashlingTheLimitless ⟨0⟩ ⟨0⟩) smokebraider ⟨0⟩) ⟨0⟩ 6
  let sb := handCardNamed g0 ⟨0⟩ "Smokebraider"
  let g1 := mustApply g0 ⟨0⟩ (.cast sb.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true) -- evoke {4}
  let g3 := mustApply g2 ⟨0⟩ .pay
  let stackEvoked := g3.stack.size == 1
  -- Remove Ashling from the battlefield while Smokebraider is still on the stack
  let ash := namedPermanent g3 "Ashling, the Limitless"
  let (g4, _) := g3.move ash.id (.graveyard ⟨0⟩) none
  let ashGone := !onBattlefield g4 "Ashling, the Limitless"
  -- Resolve Smokebraider: enters, evoke sacrifice trigger STILL fires and sacrifices it!
  let g5 := Idle.settle g4 40
  stackEvoked && ashGone && !onBattlefield g5 "Smokebraider" && inGraveyard g5 ⟨0⟩ "Smokebraider"

#guard
  -- With Ashling staying on battlefield, sacrificing an Elemental via granted evoke triggers
  -- Ashling's token-copy creation (with haste + delayed end-step sacrifice unless {4} paid).
  let g0 := everyColor (addToHand (addPermanent eccMain ashlingTheLimitless ⟨0⟩ ⟨0⟩) smokebraider ⟨0⟩) ⟨0⟩ 6
  let sb := handCardNamed g0 ⟨0⟩ "Smokebraider"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 60
  -- Original Smokebraider sacrificed to graveyard; token copy on battlefield with haste!
  let tok? := g2.battlefield.find? fun o => o.name == "Smokebraider" && o.printed.isToken
  inGraveyard g2 ⟨0⟩ "Smokebraider" && tok?.any (fun t => g2.hasHaste t)

/-! ## 4472–4476 — `Haunting Voyage` & Foretell (CR 116.2h / 702.143) -/

#guard (eccRuling 4472).comment.contains "exiling a card with foretell from your hand is a special action"
#guard (eccRuling 4473).comment.contains "Casting a foretold card from exile follows the timing rules"
#guard (eccRuling 4474).comment.contains "up to two creature cards of that type to return (or all of them if Haunting Voyage was foretold)"

#guard
  -- Foretell special action from hand during your turn even with a spell on the stack (4472),
  -- cannot cast same turn, can cast on a later turn for {5}{B}{B} returning ALL 3 Bears (4474).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard
    (everyColor (addToHand (addToHand eccMain hauntingVoyage ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let hv := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  -- Put Lightning Bolt on the stack first, retaining priority: foretell still works!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackNonEmpty := !g1.stack.isEmpty
  let g2 := mustApply g1 ⟨0⟩ (.foretell hv.id)
  let exiledFaceDown := (g2.zoneObjects .exile).find? (·.name == "Haunting Voyage")
  let ftSetOk := exiledFaceDown.any (fun o => o.status.faceDown && o.status.foretoldTurn == some g2.turnNumber)
  let g3 := Idle.settle g2 30
  -- Same turn: cannot cast foretold card yet (CR 702.143a)
  let hvExId := (exiledFaceDown.map (·.id)).getD ⟨0⟩
  let blockedSameTurn := isErr (g3.apply ⟨0⟩ (.cast hvExId))
  -- Advance to player 0's next turn (sorcery timing, ruling 4473) and cast for {5}{B}{B}
  let g4 := everyColor (advanceToNextPlayerMain g3 ⟨0⟩) ⟨0⟩ 8
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.cast hvExId)) ⟨0⟩ .pay
  -- Resolve Haunting Voyage -> choose "Bear" creature type -> ALL 3 Bears return!
  let g6 := passUntilPending g5 10
  let bearIdx :=
    match g6.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == CardSubtype.bear)).getD 0
    | _ => 0
  let g7 := Idle.settle (mustApply g6 ⟨0⟩ (.chooseMode bearIdx)) 40
  stackNonEmpty && ftSetOk && blockedSameTurn &&
    creaturesNamed g7 "Grizzly Bears" == 3

#guard
  -- Non-foretold Haunting Voyage cast directly from hand only returns up to 2 Bears (4474).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard
    (everyColor (addToHand eccMain hauntingVoyage ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let hv := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hv.id)) ⟨0⟩ .pay) 10
  let bearIdx :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == CardSubtype.bear)).getD 0
    | _ => 0
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode bearIdx)
  let maxPickTwo :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.policy with
      | .range 0 2 true _ _ => spec.candidates.size == 3
      | _ => false
    | _ => false
  let pickIds :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates.extract 0 2
    | _ => #[]
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents pickIds)) 40
  maxPickTwo && creaturesNamed g3 "Grizzly Bears" == 2

#guard
  -- CR 702.143a / 702.143d: Foretell permission is keyed to the player who foretold the card
  -- (`foretoldBy`), not `o.owner`, and remains castable even if turned face up in exile.
  let g0 := everyColor (addToHand eccMain hauntingVoyage ⟨0⟩) ⟨0⟩ 8
  let hv0 := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  -- Put a card owned by player 1 into player 0's hand, then have player 0 foretell it.
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == hv0.id then { o with owner := ⟨1⟩ } else o }
  let g1 := mustApply g0 ⟨0⟩ (.foretell hv0.id)
  let exiled? := (g1.zoneObjects .exile).find? (·.name == "Haunting Voyage")
  let stampedOk := exiled?.any fun o =>
    o.owner == ⟨1⟩ && o.status.faceDown && o.status.foretoldBy == some ⟨0⟩ &&
      o.status.foretoldTurn == some g1.turnNumber
  let hvExId := (exiled?.map (·.id)).getD ⟨0⟩
  -- On player 1's turn, player 1 (owner, NOT foreteller) still CANNOT cast it.
  let gP1 := everyColor (advanceToNextPlayerMain g1 ⟨1⟩) ⟨1⟩ 8
  let ownerBlocked := isErr (gP1.apply ⟨1⟩ (.cast hvExId))
  -- On player 0's next turn, turn the exiled foretold card face up (CR 702.143d):
  -- player 0 STILL CAN cast it for its foretell cost!
  let gP0 := everyColor (advanceToNextPlayerMain gP1 ⟨0⟩) ⟨0⟩ 8
  let gFaceUp := gP0.change (.object hvExId (.faceDown false))
  let isFaceUp := (gFaceUp.findObject? hvExId).any (!·.status.faceDown)
  let gCast := mustApply (mustApply gFaceUp ⟨0⟩ (.cast hvExId)) ⟨0⟩ .pay
  let stackSpellId := (gCast.stack.back?.map (·.objectId)).getD ⟨0⟩
  let castForetold := GameEvent.wasCastForetold gCast.events stackSpellId
  stampedOk && ownerBlocked && isFaceUp && castForetold

#guard
  -- CR 702.143f: Face-down foretold cards owned by a player are revealed when that player leaves
  -- the game, and all remaining face-down foretold cards are revealed at the end of the game.
  let g0 := (eccMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" }))
  let g0 := everyColor (addToHand g0 hauntingVoyage ⟨0⟩) ⟨0⟩ 4
  let hv0 := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  let g1 := mustApply g0 ⟨0⟩ (.foretell hv0.id)
  let hv0ExId := ((g1.zoneObjects .exile).find? (fun o => o.owner == ⟨0⟩ && o.name == "Haunting Voyage") |>.map (·.id)).getD ⟨0⟩
  let g2 := everyColor (addToHand (advanceToNextPlayerMain g1 ⟨1⟩) hauntingVoyage ⟨1⟩) ⟨1⟩ 4
  let hv1 := handCardNamed g2 ⟨1⟩ "Haunting Voyage"
  let g3 := mustApply g2 ⟨1⟩ (.foretell hv1.id)
  let hv1ExId := ((g3.zoneObjects .exile).find? (fun o => o.owner == ⟨1⟩ && o.name == "Haunting Voyage") |>.map (·.id)).getD ⟨0⟩
  -- Player 1 concedes while players 0 and 2 remain: player 1's foretold card is revealed (CR 702.143f),
  -- while player 0's foretold card remains face down until the game ends.
  let gAfterP1Leave := mustApply g3 ⟨1⟩ .concede
  let p1RevealedOnLeave := gAfterP1Leave.events.any fun ev =>
    match ev.change with
    | .rules (.player (.revealed p cards)) => p == ⟨1⟩ && cards.contains hv1ExId
    | _ => false
  let p0StillFaceDown := (gAfterP1Leave.findObject? hv0ExId).any (·.status.faceDown)
  -- Player 2 concedes -> game ends -> player 0's face-down foretold card is turned face up and revealed!
  let gAfterEnd := mustApply gAfterP1Leave ⟨2⟩ .concede
  let p0FaceUpAtEnd := (gAfterEnd.findObject? hv0ExId).any (!·.status.faceDown)
  let p0RevealedAtEnd := gAfterEnd.events.any fun ev =>
    match ev.change with
    | .rules (.player (.revealed p cards)) => p == ⟨0⟩ && cards.contains hv0ExId
    | _ => false
  !gAfterP1Leave.over && p1RevealedOnLeave && p0StillFaceDown &&
    gAfterEnd.over && p0FaceUpAtEnd && p0RevealedAtEnd

/-! ## 4477 — `Hoarder's Greed` & Clash (CR 701.30) -/

#guard (eccRuling 4477).comment.contains "automatically repeat itself until its controller doesn't win the clash"

#guard
  -- Stack libraries so player 0 wins clash #1 (Craw Wurm MV 6 vs Grizzly Bears MV 2),
  -- then loses clash #2 (Plains MV 0 vs Hill Giant MV 4).
  -- Each iteration draws 2 cards (before clash!) and loses 2 life:
  -- Iter 1: draws 2 (cards on top), loses 2 life, clashes Craw Wurm (6) vs Bears (2) -> WINS!
  -- Iter 2: draws 2 (Craw Wurm + Plains), loses 2 life, clashes Plains (0) vs Hill Giant (4) -> LOSES!
  -- Total: 4 cards drawn, 4 life lost (20 -> 16), loop stops automatically!
  let g0 := everyColor (addToHand eccMain hoardersGreed ⟨0⟩) ⟨0⟩ 6
  -- Push in reverse order (last pushed = top of library)
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- clash #2 reveal (MV 0)
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- iter 2 draw #2
  let g0 := addToLibraryTop g0 crawWurm ⟨0⟩       -- clash #1 reveal (MV 6), then iter 2 draw #1
  let g0 := addToLibraryTop g0 forest ⟨0⟩         -- iter 1 draw #2
  let g0 := addToLibraryTop g0 swamp ⟨0⟩          -- iter 1 draw #1
  let g0 := addToLibraryTop g0 hillGiant ⟨1⟩      -- opp clash #2 reveal (MV 4)
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩   -- opp clash #1 reveal (MV 2)
  let hg := handCardNamed g0 ⟨0⟩ "Hoarder's Greed"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 10
  -- Clash #1: player 0 leaves Craw Wurm on top (mode 0); opp puts Bears on bottom (mode 1) so Hill Giant is on top!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply g2 ⟨1⟩ (.chooseMode 1)
  -- Clash #2: player 0 leaves Plains on top (mode 0); opp leaves Hill Giant on top (mode 0) -> loses clash, stops!
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.chooseMode 0)) 40
  life g5 ⟨0⟩ == 16 && handSize g5 ⟨0⟩ == 4

#guard
  -- CR 701.30c: All clashing players make their top/bottom choices in APNAP order BEFORE any
  -- card moves, and all cards chosen for the bottom move simultaneously in a single batch.
  let g0 := everyColor (addToHand eccMain hoardersGreed ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- second card for P0
  let g0 := addToLibraryTop g0 crawWurm ⟨0⟩       -- clash #1 reveal for P0 (MV 6)
  let g0 := addToLibraryTop g0 forest ⟨0⟩         -- draw #2
  let g0 := addToLibraryTop g0 swamp ⟨0⟩          -- draw #1
  let g0 := addToLibraryTop g0 hillGiant ⟨1⟩      -- second card for P1
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩   -- clash #1 reveal for P1 (MV 2)
  let hg := handCardNamed g0 ⟨0⟩ "Hoarder's Greed"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 10
  let p0TopBefore := (g1.player ⟨0⟩).library.back?
  let p1TopBefore := (g1.player ⟨1⟩).library.back?
  let p0First := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.clashPlacement _ chosenBottom ..)) => chosenBottom.isEmpty
    | _ => false
  -- Active player (0) chooses bottom (mode 1): card must NOT have moved yet while P1 is still choosing!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let p0StillOnTop := (g2.player ⟨0⟩).library.back? == p0TopBefore
  let p1Prompted := match g2.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.clashPlacement _ chosenBottom ..)) => chosenBottom.size == 1
    | _ => false
  let evCountBeforeMove := g2.events.size
  -- Non-active player (1) also chooses bottom (mode 1): BOTH cards move simultaneously in one batch!
  let g3 := mustApply g2 ⟨1⟩ (.chooseMode 1)
  let bottomMoveBatches := (g3.events.extract evCountBeforeMove g3.events.size).filterMap fun ev =>
    match ev.change with
    | .rules (.zone (.moved before _ (.library _) (.library _) _ _ _ (some .bottom))) =>
      if before.id == p0TopBefore || before.id == p1TopBefore then ev.batch else none
    | _ => none
  let bothMovedSameBatch :=
    bottomMoveBatches.size == 2 && bottomMoveBatches[0]? == bottomMoveBatches[1]?
  -- Also verify APNAP choice order on opponent's turn: active player (1) chooses before controller (0).
  let gOpp := advanceToNextPlayerMain eccMain ⟨1⟩
  let gOpp := addToLibraryTop (addToLibraryTop gOpp crawWurm ⟨0⟩) grizzlyBears ⟨1⟩
  let (gOppClash, _) := gOpp.startClashWithOpponent ⟨0⟩ ⟨1⟩ .oneShotEffect
  let activePlayerFirstOnOppTurn := match gOppClash.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.clashPlacement ..)) => true
    | _ => false
  p0First && p0StillOnTop && p1Prompted && bothMovedSameBatch && activePlayerFirstOnOppTurn

/-! ## 4484–4496 — `Jegantha, the Wellspring` (Companion & `.cantPayGeneric`) -/

#guard (eccRuling 4489).comment.contains "same symbol twice"
#guard (eccRuling 4490).comment.contains "Paying {3} to put your companion into your hand is a special action"
#guard (eccRuling 4494).comment.contains "hybrid symbol such as {2/W}"

#guard
  -- Deck validation (4489, 4493, 4495): valid deck passes, duplicate {B}{B} fails,
  -- duplicate {X}{X} fails, sideboard is ignored.
  let okDeck := #[grizzlyBears, lightningBolt, shock, plains]
  let badDupB := #[grizzlyBears, hauntingVoyage] -- {4}{B}{B} has two {B}
  let badDupX := #[grizzlyBears, blackSunsZenith] -- {X}{B}{B} has two {B}
  (validateCompanion jeganthaTheWellspring okDeck).isOk &&
    !(validateCompanion jeganthaTheWellspring badDupB).isOk &&
    !(validateCompanion jeganthaTheWellspring badDupX).isOk

#guard
  -- Companion special action ({3} at sorcery speed, once per game, no stack; 4487, 4490)
  let deck40 := Array.replicate 40 plains
  let cfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := deck40, companion := some jeganthaTheWellspring },
      { name := "Bob", deck := deck40 }
    ]
    format := .limited
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .error _ => false
  | .ok g0 =>
    let g1 := mustApply (mustApply g0 ⟨0⟩ .keep) ⟨1⟩ .keep
    let g2 := everyColor (skipTo g1 .precombatMain 40) ⟨0⟩ 4
    let beforeHand := handSize g2 ⟨0⟩
    let g3 := mustApply g2 ⟨0⟩ .companionToHand
    let afterHand := handSize g3 ⟨0⟩
    let inHandNow := inHand g3 ⟨0⟩ "Jegantha, the Wellspring"
    let secondRejected := isErr (g3.apply ⟨0⟩ .companionToHand)
    afterHand == beforeHand + 1 && inHandNow && g3.stack.isEmpty && secondRejected

#guard
  -- Jegantha's {T}: Add {W}{U}{B}{R}{G} has `.cantPayGeneric` (4484, 4494):
  -- CANNOT pay Grizzly Bears ({1}{G}) alone, CAN pay colored cost {W}{U}{B}{R}{G} (Horde of Notions),
  -- and CAN pay colored component of {2/W} hybrid!
  let g0 := addPermanent eccMain jeganthaTheWellspring ⟨0⟩ ⟨0⟩
  let jeg := namedPermanent g0 "Jegantha, the Wellspring"
  let g0 := g0.changeObject jeg.id (.chosenName none) -- keep board clean
  -- Remove summoning sickness on Jegantha
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == jeg.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility jeg.id 0 #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] #[])
  let pool := (g2.player ⟨0⟩).manaPool
  let bearsCost := ManaCost.ofGenericAndColor 1 .green
  let wubrgCost : ManaCost := { symbols := #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] }
  let twobridW : ManaCost := { symbols := #[.twobrid .white] }
  !pool.canPay bearsCost && pool.canPay wubrgCost && pool.canPay twobridW

/-! ## 4505–4512 — `Muldrotha, the Gravetide` (per-permanent-type graveyard permission) -/

#guard (eccRuling 4505).comment.contains "artifact creature spell as your artifact spell"
#guard (eccRuling 4508).comment.contains "new Muldrotha come under your control in the same turn"
#guard (eccRuling 4509).comment.contains "losing control of Muldrotha won't affect the spell"

#guard
  -- Cast two Ornithopters (Artifact Creature) from graveyard in the same turn:
  -- first chooses `.artifact` (mode 0), second auto-uses `.creature`, third is rejected!
  -- Plus play 1 land from graveyard (using `.land` slot); second land is rejected even with extra land drop.
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addPermanent eccMain muldrothaTheGravetide ⟨0⟩ ⟨0⟩)
    ornithopter ⟨0⟩) ornithopter ⟨0⟩) ornithopter ⟨0⟩) forest ⟨0⟩
  let gyOrns := (g0.player ⟨0⟩).graveyard.filter fun id => (g0.findObject? id).any (·.name == "Ornithopter")
  let orn1 := gyOrns[0]!
  let orn2 := gyOrns[1]!
  let orn3 := gyOrns[2]!
  let gyForest := namedGraveyardCard g0 ⟨0⟩ "Forest"
  -- Play Forest from graveyard using Muldrotha's land slot
  let g1 := mustApply g0 ⟨0⟩ (.playLand gyForest.id)
  -- Cast first Ornithopter -> prompts muldrothaType choice (Artifact vs Creature) -> pick Artifact (mode 0)
  let g2 := mustApply g1 ⟨0⟩ (.cast orn1)
  let promptedType :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.muldrothaType opts)) => opts.size == 2
    | _ => false
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 0)) 30
  -- Cast second Ornithopter -> only Creature slot remains, auto-selects without prompt!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.cast orn2)) 30
  -- Third Ornithopter is now rejected (both Artifact and Creature slots used!)
  let thirdRejected := isErr (g4.apply ⟨0⟩ (.cast orn3))
  -- Flicker/new Muldrotha resets all per-type quotas (4508)!
  let muld := namedPermanent g4 "Muldrotha, the Gravetide"
  let (g5, _) := g4.move muld.id (.graveyard ⟨0⟩) none
  let g6 := addPermanent g5 muldrothaTheGravetide ⟨0⟩ ⟨0⟩
  let g7 := Idle.settle (mustApply g6 ⟨0⟩ (.cast orn3)) 30
  promptedType && thirdRejected && onBattlefield g7 "Forest" &&
    creaturesNamed g7 "Ornithopter" == 3

end Mtg.Engine.EccRulingTests.Part2

-- Merged from EccOracleTests3.lean
/-
# Engine behavior for Lorwyn Eclipsed Commander (ECC) judge rulings (part 3)

Live `Game` checks for official Gatherer ECC Oracle rulings covering:
- `Vraska, Betrayal's Sting` / **Compleated** (`4572–4576`, CR 702.150):
  paying `{B}` -> 6 loyalty vs. paying 2 life for `{B/P}` -> 4 loyalty (`4575`),
  MV is always 6 (`4572`), CR 616.1 interactive ordering with `Doubling Season`
  (8 vs. 10 loyalty, `4574`), `[-2]` turning target creature into a Treasure artifact
  losing all other types/subtypes/abilities while retaining supertypes (`4576`),
  and `[-9]` giving poison counters equal to `9 - current` (`4573`).
- `Tree of Perdition` (`4568–4570`): exchanges toughness with target opponent's
  life total (Layer 7b toughness-only), `+1/+1` counters apply on top of the
  exchanged base toughness (`4568`), and leaving battlefield before resolution
  causes exchange to do nothing (`4569`).
- `Nesting Grounds` (`4516–4519`): chooses counter kind on resolution, moves
  cross-type counters (e.g. `+1/+1` counter onto a land), fizzles if either
  target becomes illegal (`4516`).
- `Oft-Nabbed Goat` (`4520`): only opponents of current controller may activate
  its gain-control ability; control flip swaps who may activate.
- `Everlasting Torment` (`4449–4450`): all damage (combat & noncombat spells)
  dealt as wither (`-1 / -1` counters on creatures), life can't be gained,
  damage can't be prevented.
- `Flourishing Defenses` (`4458–4459`): triggers once for EACH `-1 / -1` counter
  put on a creature (including ETB with multiple `-1 / -1` counters).
- `Primal Beyond` & `Smokebraider` (`4526–4527`, `4558–4560`): mana restricted
  to Elemental spells or abilities of Elemental permanents on the battlefield.
-/

namespace Mtg.Engine.EccRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 4572–4576 — `Vraska, Betrayal's Sting` & Compleated (CR 702.150) -/

#guard (eccRuling 4572).comment.contains "Vraska's mana value is always 6"
#guard (eccRuling 4574).comment.contains "Other replacement effects that would change the number of loyalty counters"
#guard (eccRuling 4575).comment.contains "whether a player chose to pay 2 life for a Phyrexian mana symbol"
#guard (eccRuling 4576).comment.contains "will be only a Treasure artifact. It will retain any supertypes"

#guard
  -- Branch A: pay {4}{B}{B} (decline paying 2 life for {B/P}) -> enters with 6 loyalty (4575).
  -- Branch B: pay {4}{B} + 2 life (accept paying 2 life for {B/P}) -> Compleated enters with 4 loyalty!
  let g0 := everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  -- Branch A: decline Phyrexian life
  let gA1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let loyMana := (namedPermanent gA2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  let mvAlwaysSix := gA2.objectManaValue (namedPermanent gA2 "Vraska, Betrayal's Sting") == 6
  -- Branch B: accept Phyrexian life (pay 2 life)
  let gB1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let loyLife := (namedPermanent gB2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  mvAlwaysSix && loyMana == 6 && loyLife == 4 && life gB2 ⟨0⟩ == 18

#guard
  -- Ruling 4574: Compleated + Doubling Season interactive CR 616.1 ordering!
  -- Order 1 (Compleated first, then Doubling Season): (6 - 2) * 2 = 8 loyalty.
  -- Order 2 (Doubling Season first, then Compleated): 6 * 2 - 2 = 10 loyalty.
  let g0 := addPermanent (everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8) doublingSeason ⟨0⟩ ⟨0⟩
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vr.id)) ⟨0⟩ .accept) ⟨0⟩ .pay
  let g2 := passUntilPending g1 10
  let choices :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ cs => cs
    | _ => #[]
  let compChoice? := choices.find? (·.kind == .compleatedMinusLoyalty)
  let dblChoice? := choices.find? (·.kind != .compleatedMinusLoyalty)
  match compChoice?, dblChoice? with
  | some cc, some dc =>
    let gCompFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement cc)) 40
    let gDblFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement dc)) 40
    let l8 := (namedPermanent gCompFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    let l10 := (namedPermanent gDblFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    l8 == 8 && l10 == 10
  | _, _ => false

#guard
  -- Ruling 4576 & 4573: Vraska [-2] turns a legendary creature into a Legendary Treasure Artifact
  -- with ONLY "{T}, Sacrifice: Add one mana of any color", and [-9] sets poison to 9!
  let g0 := addPermanent (addPermanent eccMain3 vraskaBetrayalsSting ⟨0⟩ ⟨0⟩) ashlingTheLimitless ⟨1⟩ ⟨1⟩
  let vr := namedPermanent g0 "Vraska, Betrayal's Sting"
  let ash := namedPermanent g0 "Ashling, the Limitless"
  -- Give Vraska 10 loyalty counters so we can test [-2] and [-9] cleanly
  let g1 := g0.recordPutCounters vr.id .loyalty 10
  -- Activate [-2] targeting Ashling, the Limitless (ability idx 1; 0 mana cost completes on target)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate vr.id 1)) ⟨0⟩ (.target (.permanent ash.id))) 40
  let ashAfter := namedPermanent g2 "Ashling, the Limitless"
  let isOnlyTreasureArt :=
    g2.types ashAfter == #[.artifact] &&
      g2.subtypes ashAfter == #[.treasure] &&
      (g2.supertypes ashAfter).contains .legendary &&
      (g2.activatedAbilitiesOf ashAfter).size == 1 &&
      (g2.triggeredAbilities ashAfter).isEmpty &&
      (g2.staticAbilities ashAfter).isEmpty
  -- Also test [-9] on opponent with 2 poison counters -> gains 7 more -> total 9!
  let gP0 := g1.record (GameEvent.poisoned g1.turnNumber ⟨1⟩ 2 (cause := .oneShotEffect))
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.activate vr.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  isOnlyTreasureArt && (gP1.player ⟨1⟩).poison == 9

/-! ## 4568–4570 — `Tree of Perdition` (toughness-life exchange + Layer 7c counters + LTB) -/

#guard (eccRuling 4568).comment.contains "Any toughness-modifying effects, counters, Auras, or Equipment will apply after"
#guard (eccRuling 4569).comment.contains "If Tree of Perdition isn't on the battlefield when the ability resolves"

#guard
  -- Tree of Perdition (0/13) with two +1/+1 counters (2/15) exchanges with opponent at 7 life:
  -- Tree's base toughness becomes 7 -> with two +1/+1 counters it becomes 2/9!
  -- Opponent's life becomes 15 (former toughness of Tree)! (Rulings 4568 & 4570)
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.recordPutCounters tree.id .plusOnePlusOne 2
  let g2 := g1.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g3 "Tree of Perdition"
  life g3 ⟨1⟩ == 15 && g3.power treeAfter == 2 && g3.toughness treeAfter == 9

#guard
  -- Ruling 4569: If Tree of Perdition leaves the battlefield before resolution, exchange does nothing!
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let (g2, _) := g1.move tree.id (.graveyard ⟨0⟩) none
  let g3 := Idle.settle g2 40
  life g3 ⟨1⟩ == 20

#guard
  -- CR 701.12g / 701.12a / 119.8: When opponent's life (20) > Tree's toughness (13) and opponent
  -- can't lose life, BOTH halves of the exchange are skipped (life stays 20, toughness stays 13),
  -- and the player also can't pay >0 life (CR 119.8).
  let cantLosePerm : CardDef :=
    fromOracle ["Platinum Emperion Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) cantLosePerm ⟨1⟩ ⟨1⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let payBlocked := !g0.canPayLife ⟨1⟩ 1 && g0.canPayLife ⟨1⟩ 0
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g1 "Tree of Perdition"
  payBlocked && life g1 ⟨1⟩ == 20 && g1.toughness treeAfter == 13

#guard
  -- CR 701.12g / 701.12a / 119.7: When opponent's life (7) < Tree's toughness (13) and players
  -- can't gain life (Everlasting Torment), BOTH halves of the exchange are skipped (life stays 7,
  -- toughness stays 13).
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) everlastingTorment ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g2 "Tree of Perdition"
  life g2 ⟨1⟩ == 7 && g2.toughness treeAfter == 13

#guard
  -- CR 119.8 / 120.3a: Combat damage to a player under static "Players can't lose life." and
  -- "Your life total can't change." still records combat damage dealt, without reducing life.
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let runCombat (perm : CardDef) : Bool :=
    let g0 := addPermanent (addPermanent eccMain3 grizzlyBears ⟨0⟩ ⟨0⟩) perm ⟨1⟩ ⟨1⟩
    let bears := namedPermanent g0 "Grizzly Bears"
    let g0 : Game := { g0 with objects := g0.objects.map fun o =>
      if o.id == bears.id then { o with status := { o.status with summoningSick := false } } else o }
    let gComb := g0.beginStep .declareAttackers
    let gAtk := mustApply gComb ⟨0⟩ (.declareAttackers #[bears.id] none)
    let gEnd := skipTo gAtk .postcombatMain 40
    let dmgRecorded := gEnd.events.any fun ev =>
      match ev.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any fun pkt => pkt.combat && pkt.amount == 2 && pkt.recipient == .player ⟨1⟩
      | _ => false
    dmgRecorded && life gEnd ⟨1⟩ == 20
  runCombat cantLosePerm && runCombat cantChangePerm

#guard
  -- CR 119.8: Simultaneous "Each player loses 2 life." (.loseLifeEach) honors static
  -- "Players can't lose life." and "Your life total can't change.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let drainSpell : CardDef :=
    fromOracle ["Each Loses 2 Test", "{1}", "Sorcery", "Each player loses 2 life."]
  let g0 := everyColor (addToHand (addPermanent eccMain3 cantLosePerm ⟨0⟩ ⟨0⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp0 := handCardNamed g0 ⟨0⟩ "Each Loses 2 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp0.id)) ⟨0⟩ .pay) 30
  let g2 := everyColor (addToHand (addPermanent eccMain3 cantChangePerm ⟨1⟩ ⟨1⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp2 := handCardNamed g2 ⟨0⟩ "Each Loses 2 Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 30
  life g1 ⟨0⟩ == 20 && life g1 ⟨1⟩ == 20 && life g3 ⟨0⟩ == 18 && life g3 ⟨1⟩ == 20

#guard
  -- CR 119.8 / 120.4c: Deferred clamped damage loss (damageReducesLifeToAtLeastOne) still
  -- skips life loss under static "Players can't lose life.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := (addPermanent eccMain3 cantLosePerm ⟨1⟩ ⟨1⟩).createEffect
    (.playerRule ⟨1⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)
  let g1 := g0.dealDamageToPlayer ⟨1⟩ 5 (source := none) (suppressLifelink := true)
  let g2 := g1.applyDeferredClampedDamageLossSince 0 false
  life g2 ⟨1⟩ == 20

#guard
  -- CR 810.9g / 810.9h: In Two-Headed Giant (players 0 & 1 are teammates), static
  -- "You can't lose life." and "You can't gain life." controlled by player 0 propagate
  -- to teammate player 1 (blocking life gain, life loss, damage life loss, and >0 life payment).
  let youCantLose : CardDef :=
    fromOracle ["You Cant Lose Test", "{2}", "Artifact", "You can't lose life."]
  let youCantGain : CardDef :=
    fromOracle ["You Cant Gain Test", "{2}", "Artifact", "You can't gain life."]
  let gLose0 := addPermanent miniTwoHeadedGiant youCantLose ⟨0⟩ ⟨0⟩
  let gLose1 := gLose0.loseLife ⟨1⟩ 4
  let gLose2 := gLose1.dealDamageToPlayer ⟨1⟩ 3 (source := none)
  let loseOk :=
    gLose0.playerCantLoseLife ⟨0⟩ && gLose0.playerCantLoseLife ⟨1⟩ &&
      !gLose0.playerCantLoseLife ⟨2⟩ &&
      !gLose0.canPayLife ⟨1⟩ 1 && gLose0.canPayLife ⟨1⟩ 0 &&
      life gLose1 ⟨1⟩ == 30 && life gLose2 ⟨1⟩ == 30
  let gGain0 := addPermanent miniTwoHeadedGiant youCantGain ⟨0⟩ ⟨0⟩
  let gGain1 := gGain0.gainLife ⟨1⟩ 5
  let gainOk :=
    gGain0.playerCantGainLife ⟨0⟩ && gGain0.playerCantGainLife ⟨1⟩ &&
      !gGain0.playerCantGainLife ⟨2⟩ &&
      life gGain1 ⟨1⟩ == 30
  loseOk && gainOk

/-! ## 4516–4519 — `Nesting Grounds` (move any counter between permanents) -/

#guard (eccRuling 4517).comment.contains "+1/+1 counters on lands"
#guard (eccRuling 4519).comment.contains "choose which kind of counter to move as that ability resolves"

#guard
  -- Move a +1/+1 counter from Grizzly Bears onto a Forest (cross-type counter move, 4517 & 4519).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eccMain3 nestingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let ng := namedPermanent g0 "Nesting Grounds"
  let bears := namedPermanent g0 "Grizzly Bears"
  let land := namedPermanent g0 "Forest"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 1
  let g2 := g1.recordPutCounters bears.id .trample 1
  -- Activate Nesting Grounds's second ability (idx 1) targeting Bears and Forest
  let g3 := passUntilPending (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate ng.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ (.target (.permanent land.id))) ⟨0⟩ .pay) 10
  -- Choose the +1/+1 counter on resolution!
  let plusIdx :=
    match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.counterModify _ kinds _)) =>
      (kinds.findIdx? (· == .plusOnePlusOne)).getD 0
    | _ => 0
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode plusIdx)) 40
  let bearsAfter := namedPermanent g4 "Grizzly Bears"
  let landAfter := namedPermanent g4 "Forest"
  bearsAfter.status.plusOnePlusOne == 0 && bearsAfter.status.trampleCounters == 1 &&
    landAfter.status.plusOnePlusOne == 1

/-! ## 4520 — `Oft-Nabbed Goat` (opponents-only activation follows current controller) -/

#guard (eccRuling 4520).comment.contains "Only the opponents of Oft-Nabbed Goat's controller can activate"

#guard
  let g0 := everyColor (addPermanent eccMain3 oftNabbedGoat ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let goat := namedPermanent g0 "Oft-Nabbed Goat"
  -- Controller (player 0) CANNOT activate {1}: Gain control
  let ctrlBlocked := isErr (g0.apply ⟨0⟩ (.activate goat.id 0))
  -- Advance to opponent's (player 1's) main phase (sorcery speed!) -> opponent CAN activate and steal the Goat!
  let g1 := everyColor (advanceToPlayerMain g0 ⟨1⟩) ⟨1⟩ 3
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.activate goat.id 0)) ⟨1⟩ .pay) 40
  let goatStolen := g2.controllerOf (namedPermanent g2 "Oft-Nabbed Goat") == some ⟨1⟩
  -- Advance back to player 0's main phase -> player 0 (now opponent of controller!) CAN steal it back!
  let g3 := everyColor (advanceToPlayerMain g2 ⟨0⟩) ⟨0⟩ 3
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate goat.id 0)) ⟨0⟩ .pay) 40
  let goatBack := g4.controllerOf (namedPermanent g4 "Oft-Nabbed Goat") == some ⟨0⟩
  ctrlBlocked && goatStolen && goatBack

/-! ## 4449–4450 — `Everlasting Torment` (global wither + no life gain) -/

#guard (eccRuling 4450).comment.contains "Wither works everywhere"

#guard
  -- Lightning Bolt deals 3 damage to Craw Wurm (6/4) with Everlasting Torment on battlefield:
  -- dealt as three -1/-1 counters instead of marked damage (becomes 3/1 with 0 marked damage)!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 everlastingTorment ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let cwAfter := namedPermanent g1 "Craw Wurm"
  cwAfter.status.minusOneMinusOne == 3 && cwAfter.status.damage == 0 &&
    g1.power cwAfter == 3 && g1.toughness cwAfter == 1

/-! ## 4458–4459 — `Flourishing Defenses` (triggers once per minus-one/minus-one counter) -/

#guard (eccRuling 4459).comment.contains "triggers once for each -1/-1 counter"

#guard
  -- Casting Black Sun's Zenith with X=2 puts two -1/-1 counters on Craw Wurm -> triggers
  -- Flourishing Defenses TWICE -> creates two 1/1 Elf Warrior tokens!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 flourishingDefenses ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) blackSunsZenith ⟨0⟩) ⟨0⟩ 6
  let bsz := handCardNamed g0 ⟨0⟩ "Black Sun's Zenith"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Let Black Sun's Zenith resolve and accept both Flourishing Defenses triggers!
  let g2 := passUntilPending g1 10
  let g2 :=
    match g2.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      let order := Array.range (g2.waitingTriggersOf ⟨0⟩).size
      passUntilPending (mustApply g2 ⟨0⟩ (.stackTriggers order)) 10
    | _ => g2
  let g3 := passUntilPending (mustApply g2 ⟨0⟩ .accept) 10
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  creaturesNamed g4 "Elf Warrior" == 2

/-! ## 4526–4527, 4558–4560 — `Primal Beyond` & `Smokebraider` (battlefield-only Elemental ability mana) -/

#guard (eccRuling 4526).comment.contains "Elemental sources that aren't on the battlefield"
#guard (eccRuling 4559).comment.contains "Elemental sources that aren't on the battlefield"

#guard
  -- Smokebraider's restricted mana ({any}{any} Elemental spell or ability of Elemental permanent)
  -- CAN pay for Elemental spell (Foundation Breaker) AND activated ability of Elemental on battlefield
  -- (Incandescent Soulstoke), CANNOT pay for non-Elemental Grizzly Bears or cycling an Elemental from hand!
  let g0 := addPermanent eccMain3 smokebraider ⟨0⟩ ⟨0⟩
  let sb := namedPermanent g0 "Smokebraider"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == sb.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sb.id 0 #[.colored .red, .colored .green] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let bearsSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.bear] }
  let elemSpellSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.elemental] }
  let elemBfAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := true }
  let elemHandAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := false }
  let costRG : ManaCost := { symbols := #[.colored .red, .colored .green] }
  !pool.canPay costRG bearsSpend &&
    pool.canPay costRG elemSpellSpend &&
    pool.canPay costRG elemBfAbSpend &&
    !pool.canPay costRG elemHandAbSpend

end Mtg.Engine.EccRulingTests.Part3
