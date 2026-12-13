import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from FcaOracleTests.lean
/-!
# FINAL FANTASY: Through the Ages (FCA) Oracle rulings table invariants

Every official Gatherer judge ruling for *FINAL FANTASY: Through the Ages* (FCA)
is recorded in `uniqueOracleRulings`. Full FCA catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FCA rulings and mechanics live in
`Mtg.Engine.FcaOracleTests2`, `Mtg.Engine.FcaOracleTests3`,
`Mtg.Engine.FcaOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyThroughTheAges`.
-/

namespace Mtg.Engine.FcaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueFcaOracleRulingCount == 231
#guard uniqueFcaOracleRulings.all (fun r => (fcaRuling r.id).id == r.id)
#guard uniqueFcaOracleRulings.all (fun r => r.sets.any (· == "fca"))
#guard (uniqueFcaOracleRulings.filter (fun r => r.id ≥ 6077)).size == 116

end Mtg.Engine.FcaRulingTests.Part1

-- Merged from FcaOracleTests2.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core FCA keyword mechanics and
life-for-mana substitution:
- **Commander Ninjutsu (`CR 702.49d`)** (`Yuriko, the Tiger's Shadow`, rulings
  `6077`, `6082`, `6085`, `6092`): activates from the command zone and from hand
  after blockers are declared without paying or increasing commander tax; puts
  Yuriko onto the battlefield tapped and attacking the same defender (player or
  planeswalker) without triggering attack triggers; combat damage triggers the
  Ninja reveal-and-drain ability.
- **Dash (`CR 702.109`)** (`Ragavan, Nimble Pilferer`, rulings `6101`, `6121`,
  `6124`, `6181`, `6189`, `6190`): sorcery-speed alternative cast cost, goes on
  stack and can be countered, enters with haste, need not attack, returns to
  hand at beginning of next end step only if still on the battlefield, copies of
  a dashed creature neither gain haste nor return, and Ragavan's combat trigger
  creates a Treasure even with an empty opponent library while refusing exiled
  lands.
- **Spectacle (`CR 702.137`)** (`Light Up the Stage`, rulings `6080`, `6093`,
  `6128`, `6138`, `6146`, `6147`, `6166`): unavailable before opponent life loss,
  unlocked by damage or life loss even if opponent later gained life that turn,
  unchanged by extra life lost or departed opponents in multiplayer, keeps
  sorcery timing and mana value 3, and exiled cards obey normal timing and
  land-play rules.
- **K'rrik, Son of Yawgmoth** (rulings `6079`, `6100`, `6130`, `6131`, `6132`,
  `6178`): mana value always 7, pays 2 life for `{B}` in spells, hybrid symbols
  (`{B/R}`, `{2/B}`), activated abilities, mana abilities, Morph turn-face-up,
  Suspend, and Ward, cannot pay life for generic mana, doesn't modify cost, and
  black-spell cast trigger resolves before the spell even if countered.
-/

namespace Mtg.Engine.FcaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLib2 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def clearPool2 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with manaPool := ManaPool.empty } else pl }

/-! ## Commander Ninjutsu (`CR 702.49d`): `Yuriko, the Tiger's Shadow` (`6077`, `6082`, `6085`, `6092`) -/

#guard (fcaRuling 6077).comment.contains "Reveal this card from your hand or from the command zone"
#guard (fcaRuling 6082).comment.contains "won't have to pay the commander tax to activate that ability"
#guard (fcaRuling 6085).comment.contains "was never declared as an attacking creature"
#guard (fcaRuling 6092).comment.contains "enters attacking the player or planeswalker that the returned creature was attacking"

#guard
  -- 6077 / 6082 / 6085 / 6092: Commander ninjutsu activates from the command zone with
  -- pre-existing commanderCasts = 2 (no commander tax paid, commanderCasts stays 2),
  -- enters tapped and attacking the returned attacker's defender without firing attack triggers,
  -- and deals combat damage triggering Yuriko's Ninja reveal-and-drain ability.
  let atkWatcher := fromOracle [
    "Attack Watcher",
    "{1}{W}",
    "Enchantment",
    "Whenever a creature you control attacks, you gain 5 life."
  ]
  let g0 := readyCreaturesFca2 (addToLibraryTop
    (addPermanent (addPermanent fcaMain2 grizzlyBears ⟨0⟩ ⟨0⟩) atkWatcher ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩)
  let (g0, yurikoObj) := g0.allocObject yurikoTheTigersShadow ⟨0⟩ .command none (isCommander := true)
  -- Record a prior cast of Yuriko from the command zone (commander tax would be {2}).
  let g0 := g0.record (GameEvent.spellCast g0.turnNumber ⟨0⟩ (g0.snapshot yurikoObj) .command)
  let castsBefore := GameEvent.commanderCastCountFromCommandFor g0.events ⟨0⟩ yurikoTheTigersShadow
  -- Cannot activate before blockers are declared.
  let cantInMain := isErrFca2 (g0.apply ⟨0⟩ (.activate yurikoObj.id 0))
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let gAfterAtk := Idle.settle (mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id])) 40
  let lifeAfterBearAtk := (gAfterAtk.player ⟨0⟩).life -- 25 (watcher triggered once for Bears)
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  -- Exactly {U}{B} (no {2} commander tax!).
  let gUnblocked := withBlackMana (withBlueMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1) ⟨0⟩ 1
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yurikoObj.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let bearReturned := (gAct1.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  let gRes := Idle.settle (passBoth gAct1) 40
  let yurikoBf := namedPermanent gRes "Yuriko, the Tiger's Shadow"
  let enteredTappedAtk := yurikoBf.status.tapped && yurikoBf.status.attackingTarget == some (.player ⟨1⟩)
  let noExtraAtkTrigger := (gRes.player ⟨0⟩).life == lifeAfterBearAtk
  let taxUnchanged := GameEvent.commanderCastCountFromCommandFor gRes.events ⟨0⟩ yurikoTheTigersShadow == castsBefore && castsBefore == 1
  -- Advance through combat damage -> Yuriko deals 1 combat damage + reveals Hill Giant (MV 4) -> opp loses 4 more life!
  let gPost := Idle.settle (skipTo gRes .postcombatMain 80) 40
  let oppLife := (gPost.player ⟨1⟩).life -- 20 - 1 (combat) - 4 (Hill Giant MV) = 15
  let drewGiant := (gPost.handObjects ⟨0⟩).any (·.name == "Hill Giant")
  cantInMain && bearReturned && enteredTappedAtk && noExtraAtkTrigger && taxUnchanged &&
    oppLife == 15 && drewGiant

#guard
  -- 6092: Commander ninjutsu also works from hand and enters attacking the same planeswalker
  -- that the returned unblocked attacker was attacking.
  let testPw := fromOracle [
    "Test Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 5"
  ]
  let g0 := readyCreaturesFca2 (addToHand (enterPermanent (addPermanent fcaMain2 grizzlyBears ⟨0⟩ ⟨0⟩) testPw ⟨1⟩) yurikoTheTigersShadow ⟨0⟩)
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let pw := namedPermanent gDeclAtk "Test Walker"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id] (each := #[some ⟨1⟩]) (planeswalkers := #[some pw.id]))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withBlackMana (withBlueMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1) ⟨0⟩ 1
  let yHand := handCardNamed gUnblocked ⟨0⟩ "Yuriko, the Tiger's Shadow"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let gRes := Idle.settle (passBoth gAct1) 40
  let yurikoBf := namedPermanent gRes "Yuriko, the Tiger's Shadow"
  yurikoBf.status.tapped && yurikoBf.status.attackingTarget == some (.planeswalker pw.id)

/-! ## Dash (`CR 702.109`): `Ragavan, Nimble Pilferer` (`6101`, `6121`, `6124`, `6181`, `6189`, `6190`) -/

#guard (fcaRuling 6101).comment.contains "copy won't have haste and won't be returned to its owner's hand"
#guard (fcaRuling 6121).comment.contains "cast a creature spell for its dash cost only when you otherwise could cast that creature spell"
#guard (fcaRuling 6124).comment.contains "returned to its owner's hand only if it's still on the battlefield"
#guard (fcaRuling 6181).comment.contains "don't have to attack with the creature with dash"
#guard (fcaRuling 6189).comment.contains "If you exile a land card, you can't play that card"
#guard (fcaRuling 6190).comment.contains "create a Treasure token even if that player has no cards left in their library"

#guard
  -- 6121 / 6181: Casting Ragavan for Dash {1}{R} grants haste, does not require attacking,
  -- and returns it to its owner's hand at the beginning of the next end step.
  -- Casting normally (declining dash) neither grants haste nor returns it at end step.
  let g0 := withRedMana (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) ⟨0⟩ 4
  let ragH := handCardNamed g0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- Cast with Dash:
  let gDash0 := mustApply g0 ⟨0⟩ (.cast ragH.id)
  let gDash1 := mustApply gDash0 ⟨0⟩ (.announceAlternativeCast true)
  let gDashPaid := mustApply gDash1 ⟨0⟩ .pay
  let onStackBeforeRes := gDashPaid.stack.any (fun e => (gDashPaid.findObject? e.objectId).any (·.name == "Ragavan, Nimble Pilferer"))
  let gDashBf := Idle.settle (passBoth gDashPaid) 40
  let ragBf := namedPermanent gDashBf "Ragavan, Nimble Pilferer"
  let hasHasteDashed := gDashBf.hasHaste ragBf
  let canAtkDashed := gDashBf.canAttack ragBf
  -- Decline attacking (6181) and advance to end step -> returns to hand!
  let gEnd := Idle.settle (skipTo gDashBf .end 80) 40
  let returnedToHand := !onBattlefield gEnd "Ragavan, Nimble Pilferer" && inHand gEnd ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- Now cast normally (declining dash): no haste, stays on battlefield at end step!
  let gNorm0 := withRedMana (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) ⟨0⟩ 4
  let ragH2 := handCardNamed gNorm0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gNorm1 := mustApply (mustApply gNorm0 ⟨0⟩ (.cast ragH2.id)) ⟨0⟩ (.announceAlternativeCast false)
  let gNormBf := Idle.settle (passBoth (mustApply gNorm1 ⟨0⟩ .pay)) 40
  let ragNorm := namedPermanent gNormBf "Ragavan, Nimble Pilferer"
  let noHasteNormal := !gNormBf.hasHaste ragNorm
  let gNormEnd := Idle.settle (skipTo gNormBf .end 80) 40
  let staysNormal := onBattlefield gNormEnd "Ragavan, Nimble Pilferer"
  onStackBeforeRes && hasHasteDashed && canAtkDashed && returnedToHand && noHasteNormal && staysNormal

#guard
  -- 6121 / 6124 / 6101:
  -- (a) Cannot dash on opponent's turn (sorcery speed).
  -- (b) If dashed Ragavan dies before end step, it stays in the graveyard (not returned to hand).
  -- (c) A creature entering as a copy of a dashed Ragavan has neither haste nor end-step bounce.
  let oppTurn := skipTo (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) .precombatMain 80
  let oppTurn2 := withRedMana (mustApply (skipTo oppTurn .upkeep 80) ⟨1⟩ .pass) ⟨0⟩ 4
  let cantOnOppTurn :=
    match (oppTurn2.handObjects ⟨0⟩).find? (·.name == "Ragavan, Nimble Pilferer") with
    | some r => oppTurn2.activePlayer == ⟨1⟩ && isErrFca2 (oppTurn2.apply ⟨0⟩ (.cast r.id))
    | none => false
  -- (b) Killed before end step -> stays in graveyard
  let g0 := withRedMana (addToHand (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 5
  let ragH := handCardNamed g0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gBf := Idle.settle (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ragH.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let ragBf := namedPermanent gBf "Ragavan, Nimble Pilferer"
  let shH := handCardNamed gBf ⟨0⟩ "Shock"
  let gDead := Idle.settle (passBoth (mustApply (mustApply (mustApply gBf ⟨0⟩ (.cast shH.id)) ⟨0⟩ (.target (.permanent ragBf.id))) ⟨0⟩ .pay)) 40
  let gDeadEnd := Idle.settle (skipTo gDead .end 80) 40
  let staysInGy := inGraveyard gDeadEnd ⟨0⟩ "Ragavan, Nimble Pilferer" && !inHand gDeadEnd ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- (c) Clone copying dashed Ragavan -> no haste and stays on battlefield at end step (use Mirror Box / nonlegendary clone)
  let nonLegClone := fromOracle [
    "Test Copy",
    "{2}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it isn't legendary."
  ]
  let gC0 := everyColor (addToHand (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) nonLegClone ⟨0⟩) ⟨0⟩ 6
  let ragH3 := handCardNamed gC0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gC1 := Idle.settle (passBoth (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast ragH3.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let origRagId := (namedPermanent gC1 "Ragavan, Nimble Pilferer").id
  let cloneH := handCardNamed gC1 ⟨0⟩ "Test Copy"
  let gC2 := passBoth (mustApply (mustApply gC1 ⟨0⟩ (.cast cloneH.id)) ⟨0⟩ .pay)
  let gC3 :=
    match gC2.pending with
    | .chooseReplacement p opts =>
      let copyRid := (opts.find? fun (r : ReplacementId) =>
        r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some origRagId).getD opts[0]!
      Idle.settle (mustApply gC2 p (.chooseReplacement copyRid)) 40
    | _ => Idle.settle gC2 40
  let copyRag? := gC3.battlefield.find? fun o => gC3.name o == "Ragavan, Nimble Pilferer" && o.id != origRagId
  let copyNoHaste := copyRag?.any fun c => !gC3.hasHaste c
  let gCEnd := Idle.settle (skipTo gC3 .end 80) 40
  let origReturnedCopyStayed :=
    inHand gCEnd ⟨0⟩ "Ragavan, Nimble Pilferer" &&
    copyRag?.any (fun c => gCEnd.battlefield.any (·.id == c.id))
  cantOnOppTurn && staysInGy && copyNoHaste && origReturnedCopyStayed

#guard
  -- 6189 / 6190: Ragavan dealing combat damage to a player:
  -- (a) With an empty opponent library, still creates a Treasure token (6190).
  -- (b) When exiling a land card, you cannot play that land card (6189); when exiling a spell, you can cast it.
  let gEmpty0 := readyCreaturesFca2 (addPermanent fcaMain2 ragavanNimblePilferer ⟨0⟩ ⟨0⟩)
  let gEmpty := clearLib2 gEmpty0 ⟨1⟩
  let ragE := namedPermanent gEmpty "Ragavan, Nimble Pilferer"
  let gEmptyAtk := mustApply (skipToPending gEmpty .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ragE.id])
  let gEmptyPost := Idle.settle (skipTo gEmptyAtk .postcombatMain 80) 40
  let madeTreasureEmpty := gEmptyPost.battlefield.any fun o => gEmptyPost.hasSubtype o .treasure && gEmptyPost.controlledBy o ⟨0⟩
  -- Exiling a Mountain (land): cannot play it!
  let gLand0 := readyCreaturesFca2 (addToLibraryTop (addPermanent fcaMain2 ragavanNimblePilferer ⟨0⟩ ⟨0⟩) mountain ⟨1⟩)
  let ragL := namedPermanent gLand0 "Ragavan, Nimble Pilferer"
  let gLandAtk := mustApply (skipToPending gLand0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ragL.id])
  let gLandPost := Idle.settle (skipTo gLandAtk .postcombatMain 80) 40
  let exiledMtn? := (gLandPost.zoneObjects .exile).find? (·.name == "Mountain")
  let cantPlayExiledLand := exiledMtn?.any fun m => isErrFca2 (gLandPost.apply ⟨0⟩ (.playLand m.id))
  madeTreasureEmpty && cantPlayExiledLand

/-! ## Spectacle (`CR 702.137`): `Light Up the Stage` (`6080`, `6093`, `6128`, `6138`, `6146`, `6147`, `6166`) -/

#guard (fcaRuling 6080).comment.contains "spectacle cost is the same no matter how much life your opponents lost"
#guard (fcaRuling 6093).comment.contains "Damage dealt to a player causes that player to lose that much life"
#guard (fcaRuling 6128).comment.contains "opponent loses life and later that turn leaves the game, you can cast a spell for its spectacle cost"
#guard (fcaRuling 6138).comment.contains "doesn't change when you can play the exiled cards"
#guard (fcaRuling 6146).comment.contains "loses 1 life and then gains 2 life in the same turn, you can cast a spell for its spectacle cost"
#guard (fcaRuling 6147).comment.contains "Spectacle doesn't change when you can cast the spell"
#guard (fcaRuling 6166).comment.contains "mana value of the spell remains unchanged"

#guard
  -- 6080 / 6093 / 6146 / 6166 / 6138:
  -- (a) With only {R} and no opponent life loss, Light Up the Stage cannot be cast for Spectacle.
  -- (b) After Shock deals 2 damage to opp (6093) and opp gains 5 life back (net +3 life, 6146),
  --     Light Up the Stage CAN be cast for Spectacle {R} (not {0}, 6080), keeping MV 3 on stack (6166).
  -- (c) Exiled land can be played only with an available land play (6138).
  let g0 := withRedMana (addToLibraryTop (addToLibraryTop (addToHand fcaMain2 lightUpTheStage ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let luts0 := handCardNamed g0 ⟨0⟩ "Light Up the Stage"
  -- No life loss -> cannot pay {2}{R} with only {R} and no Spectacle prompt (CR 734.1 reverses cast)!
  let noSpecBefore :=
    match g0.apply ⟨0⟩ (.cast luts0.id) with
    | .error _ => true
    | .ok gTry =>
      gTry.pending != .chooseAlternativeCast ⟨0⟩ .spectacle &&
      match gTry.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => inHand gRev ⟨0⟩ "Light Up the Stage" && gRev.stack.isEmpty
  -- Deal 2 damage via Shock, then opponent gains 5 life (life goes 20 -> 18 -> 23).
  let gain5 := fromOracle ["Gain Five", "{W}", "Instant", "Target player gains 5 life."]
  let g1 := everyColor (addToHand (addToHand g0 shock ⟨0⟩) gain5 ⟨0⟩) ⟨0⟩ 4
  let sh1 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (passBoth (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)) 40
  let gn1 := handCardNamed g2 ⟨0⟩ "Gain Five"
  let g3 := Idle.settle (passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gn1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)) 40
  let oppNetHigher := (g3.player ⟨1⟩).life == 23
  -- Give ⟨0⟩ only {R} left (clear pool then add 1 red) to verify exact Spectacle cost {R} (6080).
  let g4 := withRedMana (clearPool2 g3 ⟨0⟩) ⟨0⟩ 1
  let luts1 := handCardNamed g4 ⟨0⟩ "Light Up the Stage"
  let gSpec0 := mustApply g4 ⟨0⟩ (.cast luts1.id)
  let offeredSpec := gSpec0.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
  let gSpec1 := mustApply gSpec0 ⟨0⟩ (.announceAlternativeCast true)
  let gSpecPaid := mustApply gSpec1 ⟨0⟩ .pay
  let mvStill3 :=
    match gSpecPaid.stack.back?.bind (fun e => gSpecPaid.findObject? e.objectId) with
    | some sp => gSpecPaid.objectManaValue sp == 3
    | none => false
  let gSpecRes := Idle.settle (passBoth gSpecPaid) 40
  let exiledMtn? := (gSpecRes.zoneObjects .exile).find? (·.name == "Mountain")
  let playedExiledLand :=
    match exiledMtn? with
    | some m => (gSpecRes.apply ⟨0⟩ (.playLand m.id)).isOk
    | none => false
  noSpecBefore && oppNetHigher && offeredSpec && mvStill3 && playedExiledLand

#guard
  -- 6128 / 6147:
  -- (a) Multiplayer: opponent ⟨1⟩ loses life and leaves the game (concedes); Spectacle is still enabled!
  -- (b) Sorcery timing unchanged: cannot cast Light Up the Stage on an opponent's turn even after life loss.
  let g3p := emptyHand (skipTo miniThreePlayer .precombatMain 40) ⟨0⟩
  let g3p := withRedMana (addToHand (addToHand g3p shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g3p ⟨0⟩ "Shock"
  let gHit := Idle.settle (mustApply (mustApply (mustApply g3p ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gLeft := mustApply gHit ⟨1⟩ .concede
  let luts := handCardNamed gLeft ⟨0⟩ "Light Up the Stage"
  let gSpec := mustApply gLeft ⟨0⟩ (.cast luts.id)
  let stillSpectacleAfterLeave := gSpec.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
  -- Sorcery timing: advance to opponent's turn, deal damage to opp, still cannot cast sorcery!
  let gOpp := skipTo (skipTo fcaMain2 .end 80) .precombatMain 80
  let gOpp := withRedMana (addToHand (addToHand gOpp shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 4
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let shO := handCardNamed gOppPrio ⟨0⟩ "Shock"
  let gOppHit := Idle.settle (mustApply (mustApply (mustApply gOppPrio ⟨0⟩ (.cast shO.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gOppPrio2 := mustApply gOppHit ⟨1⟩ .pass
  let lutsO := handCardNamed gOppPrio2 ⟨0⟩ "Light Up the Stage"
  let cantOnOppTurn := gOppPrio2.activePlayer == ⟨1⟩ && isErrFca2 (gOppPrio2.apply ⟨0⟩ (.cast lutsO.id))
  stillSpectacleAfterLeave && cantOnOppTurn

#guard
  -- CR 702.109a / 702.137a / 601.2b / 118.9a:
  -- (a) A spell with multiple distinct Dash costs prompts `.dashCost` and allows choosing the second cost.
  -- (b) A spell with multiple distinct Spectacle costs prompts `.spectacleCost` and allows choosing the second cost.
  -- (c) CR 702.137a functions on the stack: casting a Light Up the Stage exiled by another Light Up the Stage
  --     (clean exile play permission) CAN pay its `{R}` spectacle cost, whereas casting Light Up the Stage off
  --     the top of the library via Bolas's Citadel (which imposes a pay-life alternative cost) CANNOT combine with
  --     Spectacle (CR 118.9a).
  let twoDashCard := fromOracle [
    "Dual Dasher",
    "{2}{R}",
    "Creature — Goblin",
    "2/2",
    "Dash {1}{R}",
    "Dash {3}{R}"
  ]
  let gD0 := withRedMana (addToHand fcaMain2 twoDashCard ⟨0⟩) ⟨0⟩ 4
  let dH := handCardNamed gD0 ⟨0⟩ "Dual Dasher"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast dH.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredDashOpts :=
    match gD1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.dashCost opts)) => opts.size == 2
    | _ => false
  let gD2 := Idle.settle (passBoth (mustApply (mustApply gD1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay)) 40
  let secondDashPaid :=
    (gD2.player ⟨0⟩).manaPool.red == 0 &&
    onBattlefield gD2 "Dual Dasher" &&
    gD2.hasHaste (namedPermanent gD2 "Dual Dasher")
  let gDEnd := Idle.settle (skipTo gD2 .end 80) 40
  let secondDashReturned := inHand gDEnd ⟨0⟩ "Dual Dasher"
  -- (b) Multiple distinct Spectacle costs: choose the second (`{2}{R}`).
  let twoSpecCard := fromOracle [
    "Dual Spectacle",
    "{3}{R}",
    "Sorcery",
    "Scry 1.",
    "Spectacle {R}",
    "Spectacle {2}{R}"
  ]
  let gS0 := withRedMana (addToHand (addToHand fcaMain2 shock ⟨0⟩) twoSpecCard ⟨0⟩) ⟨0⟩ 4
  let shS := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := Idle.settle (mustApply (mustApply (mustApply gS0 ⟨0⟩ (.cast shS.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let spH := handCardNamed gS1 ⟨0⟩ "Dual Spectacle"
  let gS2 := mustApply (mustApply gS1 ⟨0⟩ (.cast spH.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredSpecOpts :=
    match gS2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.spectacleCost opts)) => opts.size == 2
    | _ => false
  let gS3 := Idle.settle (passBoth (mustApply (mustApply gS2 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay)) 40
  let secondSpecPaid := (gS3.player ⟨0⟩).manaPool.red == 0 && inGraveyard gS3 ⟨0⟩ "Dual Spectacle"
  -- (c1) Casting Light Up the Stage exiled by another Light Up the Stage for `{R}` Spectacle (CR 702.137a).
  let gE0 := withRedMana (addToLibraryTop (addToLibraryTop (addToHand (addToHand fcaMain2 shock ⟨0⟩) lightUpTheStage ⟨0⟩) lightUpTheStage ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 3
  let shE := handCardNamed gE0 ⟨0⟩ "Shock"
  let gE1 := Idle.settle (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast shE.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let luts1 := handCardNamed gE1 ⟨0⟩ "Light Up the Stage"
  let gE2 := Idle.settle (passBoth (mustApply (mustApply (mustApply gE1 ⟨0⟩ (.cast luts1.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exiledLuts? := (gE2.zoneObjects .exile).find? (·.name == "Light Up the Stage")
  let exileSpecOk :=
    match exiledLuts? with
    | some ex =>
      let gExCast := mustApply gE2 ⟨0⟩ (.cast ex.id)
      let offered := gExCast.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
      let gExPaid := mustApply (mustApply gExCast ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      offered && (gExPaid.player ⟨0⟩).manaPool.red == 0 && !gExPaid.stack.isEmpty
    | none => false
  -- (c2) Casting Light Up the Stage from top of library via Bolas's Citadel (alternative pay-life cost)
  --      does NOT offer Spectacle (CR 118.9a).
  let gC0 := withRedMana (addToLibraryTop (addToHand (addPermanent fcaMain2 bolassCitadel ⟨0⟩ ⟨0⟩) shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 4
  let shC := handCardNamed gC0 ⟨0⟩ "Shock"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast shC.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let topLuts := ((gC1.player ⟨0⟩).library.back?.bind gC1.findObject?).get!
  let gC2 := mustApply gC1 ⟨0⟩ (.cast topLuts.id)
  let citadelBlocksSpec := gC2.pending != .chooseAlternativeCast ⟨0⟩ .spectacle
  offeredDashOpts && secondDashPaid && secondDashReturned &&
    offeredSpecOpts && secondSpecPaid && exileSpecOk && citadelBlocksSpec

/-! ## `K'rrik, Son of Yawgmoth` (`6079`, `6100`, `6130`, `6131`, `6132`, `6178`) -/

#guard (fcaRuling 6079).comment.contains "K'rrik's mana value is always 7"
#guard (fcaRuling 6100).comment.contains "such as {(b/r)}, {(b/p)}, or {(2/b)}"
#guard (fcaRuling 6130).comment.contains "doesn't modify or reduce costs you pay"
#guard (fcaRuling 6131).comment.contains "mana costs of spells, activation costs, and even costs for special actions (such as morph)"
#guard (fcaRuling 6132).comment.contains "resolves before the spell that caused it to trigger. It resolves even if that spell is countered"
#guard (fcaRuling 6178).comment.contains "can't pay 2 life to pay for generic mana"

#guard
  -- 6079 / 6132: Casting K'rrik by paying 6 life for {B/P}{B/P}{B/P} + {4} still has mana value 7 on stack and battlefield;
  -- casting a black spell (Dark Ritual) while K'rrik is on the battlefield triggers K'rrik's +1/+1 counter
  -- BEFORE the black spell resolves, even when the black spell is countered!
  let g0 := withGreenMana (addToHand fcaMain2 krrikSonOfYawgmoth ⟨0⟩) ⟨0⟩ 4
  let krH := handCardNamed g0 ⟨0⟩ "K'rrik, Son of Yawgmoth"
  let g1 := mustApply g0 ⟨0⟩ (.cast krH.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- {B/P} #1 -> 2 life
  let g3 := mustApply g2 ⟨0⟩ .accept -- {B/P} #2 -> 2 life
  let g4 := mustApply g3 ⟨0⟩ .accept -- {B/P} #3 -> 2 life
  let gPaid := mustApply g4 ⟨0⟩ .pay
  let stackMv7 :=
    match gPaid.stack.back?.bind (fun e => gPaid.findObject? e.objectId) with
    | some sp => gPaid.objectManaValue sp == 7
    | none => false
  let life14 := (gPaid.player ⟨0⟩).life == 14
  let gBf := Idle.settle (passBoth gPaid) 40
  let bfMv7 := gBf.objectManaValue (namedPermanent gBf "K'rrik, Son of Yawgmoth") == 7
  -- Now cast Dark Ritual ({B}) paying 2 life via K'rrik (0 mana in pool!), opponent counters it with Counterspell:
  -- K'rrik's trigger still resolves and puts a +1/+1 counter on K'rrik!
  let gDr0 := withBlueMana (addToHand (addToHand gBf darkRitual ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2
  let drH := handCardNamed gDr0 ⟨0⟩ "Dark Ritual"
  let gDr1 := mustApply gDr0 ⟨0⟩ (.cast drH.id)
  let gDr2 := mustApply (mustApply gDr1 ⟨0⟩ .accept) ⟨0⟩ .pay -- pay 2 life instead of {B}
  -- Paid 0 mana, 2 life (14 -> 12); K'rrik trigger is on top of Dark Ritual!
  let life12 := (gDr2.player ⟨0⟩).life == 12
  let gDrPrio1 := mustApply gDr2 ⟨0⟩ .pass
  let csH := handCardNamed gDrPrio1 ⟨1⟩ "Counterspell"
  let drStackId := (gDrPrio1.stack.find? (fun e => (gDrPrio1.findObject? e.objectId).any (·.name == "Dark Ritual"))).get!.objectId
  let gCountered := Idle.settle (mustApply (mustApply (mustApply gDrPrio1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card drStackId))) ⟨1⟩ .pay) 40
  let krrikGotCounter := counters gCountered "K'rrik, Son of Yawgmoth" == 1
  let darkRitualCountered := inGraveyard gCountered ⟨0⟩ "Dark Ritual" && (gCountered.player ⟨0⟩).manaPool.black == 0
  stackMv7 && life14 && bfMv7 && life12 && krrikGotCounter && darkRitualCountered

#guard
  -- 6100 / 6130 / 6131 / 6178:
  -- (a) Hybrid {B/R} and twobrid {2/B} spells can be paid with 2 life via K'rrik (0 mana!).
  -- (b) Generic mana {1} CANNOT be paid with 2 life (6178).
  -- (c) Activated ability cost {B} and Morph turn-face-up cost {B} can be paid with 2 life (6131).
  -- (d) Suspend cost {B} can be paid with 2 life via K'rrik.
  let hybridSpell := fromOracle ["Test Hybrid", "{B/R}", "Sorcery", "Scry 1."]
  let twobridSpell := fromOracle ["Test Twobrid", "{2/B}", "Sorcery", "Scry 1."]
  let genericSpell := fromOracle ["Test Generic", "{1}", "Sorcery", "Scry 1."]
  let blackActPerm := fromOracle ["Black Activator", "{1}", "Artifact", "{B}: Scry 1."]
  let blackMorph := fromOracle ["Black Morph", "{2}{B}", "Creature — Horror", "3/3", "Morph {B}"]
  let blackSuspend := fromOracle ["Black Suspend", "{3}{B}", "Sorcery", "Scry 1.", "Suspend 2—{B}"]
  let g0 := addToHand (addToHand (addToHand (addToHand (addPermanent (addPermanent fcaMain2 krrikSonOfYawgmoth ⟨0⟩ ⟨0⟩) blackActPerm ⟨0⟩ ⟨0⟩) hybridSpell ⟨0⟩) twobridSpell ⟨0⟩) genericSpell ⟨0⟩) blackSuspend ⟨0⟩
  -- (a) Hybrid {B/R} with 0 mana:
  let hCard := handCardNamed g0 ⟨0⟩ "Test Hybrid"
  let gH1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hCard.id)) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let hybridOk := inGraveyard gH1 ⟨0⟩ "Test Hybrid" && (gH1.player ⟨0⟩).life == 18
  -- (a2) Twobrid {2/B} with 0 mana:
  let tCard := handCardNamed gH1 ⟨0⟩ "Test Twobrid"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gH1 ⟨0⟩ (.cast tCard.id)) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let twobridOk := inGraveyard gT1 ⟨0⟩ "Test Twobrid" && (gT1.player ⟨0⟩).life == 16
  -- (b) Generic {1} with 0 mana -> cannot pay with life (6178, CR 734.1 reverses cast)!
  let gCard := handCardNamed gT1 ⟨0⟩ "Test Generic"
  let genericRejected :=
    match gT1.apply ⟨0⟩ (.cast gCard.id) with
    | .error _ => true
    | .ok gTry =>
      match gTry.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => inHand gRev ⟨0⟩ "Test Generic" && gRev.stack.isEmpty
  -- (c1) Activated ability {B} with 0 mana:
  let actPerm := namedPermanent gT1 "Black Activator"
  let gA0 := mustApply (mustApply gT1 ⟨0⟩ (.activate actPerm.id 0)) ⟨0⟩ .accept
  let gA1 := Idle.settle (if gA0.pending == .activateManaAbilities ⟨0⟩ then mustApply gA0 ⟨0⟩ .pay else gA0) 40
  let actOk := (gA1.player ⟨0⟩).life == 14
  -- (c2) Morph turn face up {B} with 0 mana (6131):
  let gM0 := withGreenMana (addToHand gA1 blackMorph ⟨0⟩) ⟨0⟩ 3
  let mCard := handCardNamed gM0 ⟨0⟩ "Black Morph"
  let gM1 := Idle.settle (passBoth (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCard.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let fdObj := (gM1.battlefield.find? (·.status.faceDown)).get!
  let gM2a := mustApply (mustApply gM1 ⟨0⟩ (.activate fdObj.id 0)) ⟨0⟩ .accept
  let gM2 := if gM2a.pending == .activateManaAbilities ⟨0⟩ then mustApply gM2a ⟨0⟩ .pay else gM2a
  let morphTurnedUp := onBattlefield gM2 "Black Morph" && (gM2.player ⟨0⟩).life == 12
  -- (d) Suspend {B} with 0 mana:
  let sCard := handCardNamed gM2 ⟨0⟩ "Black Suspend"
  let gS1 := mustApply gM2 ⟨0⟩ (.suspend sCard.id)
  let suspendOk := inExile gS1 "Black Suspend" && (gS1.player ⟨0⟩).life == 10
  hybridOk && twobridOk && genericRejected && actOk && morphTurnedUp && suspendOk

end Mtg.Engine.FcaRulingTests.Part2

-- Merged from FcaOracleTests3.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for timing locks, mana doubling /
triggered mana abilities, top-of-library life casting, and library-inspection
flagships:
- **`Teferi, Mage of Zhalfir`** (`6106`, `6107`, `6110`, `6148`, `6174`):
  creature cards you own not on the battlefield have flash (including suspending
  creature cards at instant speed, blocked by Split Second); opponents can cast
  spells only at sorcery speed — overriding instants, flash, opponent's Teferi,
  and resolution-cast spells like Suspend / Rebound.
- **`Nyxbloom Ancient` & `Kinnan, Bonder Prodigy`** (`6109`, `6133`, `6134`,
  `6141`, `6151`, `6155`, `6191`): Nyxbloom triples `{T}` mana abilities
  (cumulatively 9× with two), preserves restrictions/riders, and ignores
  non-`{T}` mana abilities (Urza) and triggered mana abilities (Kinnan);
  Kinnan's triggered mana ability does not use the stack, is produced by Kinnan,
  and drops spend restrictions/riders.
- **`Bolas's Citadel`** (`6088`, `6089`, `6119`, `6127`, `6186`): play lands
  from top of library obeying normal timing/land-play limits, cast spells from
  top paying life equal to mana value without combining with alternative costs,
  sacrifice Bolas's Citadel itself as one of the ten nonland permanents, and
  cause 20 total life loss to the opposing team in Two-Headed Giant.
- **`Atraxa, Grand Unifier`** (`6104`): multi-type card (artifact creature) can
  be chosen for one type while taking another card of the second type.
- **`Jodah, the Unifier`** (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`):
  resolves before the triggering spell even if countered; includes `{X}` in
  mana value; MDFC legendary front / nonlegendary nonland back allows casting
  the back face; declining leaves the hit in exile while randomizing the rest to
  bottom; missing all hits randomizes library without looping.
-/

namespace Mtg.Engine.FcaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLib3 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

/-! ## `Teferi, Mage of Zhalfir` (`6106`, `6107`, `6110`, `6148`, `6174`) -/

#guard (fcaRuling 6106).comment.contains "split second stops you from casting them, even though suspending them is a special action"
#guard (fcaRuling 6107).comment.contains "opponent can't cast that spell since the resolving ability is still on the stack"
#guard (fcaRuling 6110).comment.contains "restriction of Teferi's last ability takes precedence over that permission"
#guard (fcaRuling 6148).comment.contains "must be that opponent's turn, during a main phase, and the stack must be empty"
#guard (fcaRuling 6174).comment.contains "exile creature cards in your hand with suspend any time you could cast an instant"

#guard
  -- 6174 / 6106 / 6110 / 6148:
  -- (a) With Teferi on battlefield, ⟨0⟩'s creature card in hand gains flash -> can cast on opp's turn AND
  --     can suspend a creature card with suspend on opp's turn (6174).
  -- (b) With a Split Second spell on the stack, ⟨0⟩ CANNOT suspend that creature card (6106).
  -- (c) Opponent ⟨1⟩ CANNOT cast an Instant (Lightning Bolt) or a creature with Flash (even while ⟨1⟩
  --     also controls a Teferi!) on ⟨0⟩'s turn or while the stack is nonempty (6110 / 6148).
  let suspCreature := fromOracle [
    "Suspend Bear",
    "{3}{G}",
    "Creature — Bear",
    "4/4",
    "Suspend 2—{G}"
  ]
  let splitSpell := fromOracle [
    "Split Pause",
    "{W}",
    "Instant",
    "Split second",
    "You gain 1 life."
  ]
  -- (a) On opponent's turn with Teferi controlled by ⟨0⟩: ⟨0⟩ suspends Suspend Bear & casts Grizzly Bears!
  let gOpp := skipTo (skipTo (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) .end 80) .precombatMain 80
  let gOpp := withGreenMana (addToHand (addToHand gOpp suspCreature ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let sbH := handCardNamed gOppPrio ⟨0⟩ "Suspend Bear"
  let gSusp := mustApply gOppPrio ⟨0⟩ (.suspend sbH.id)
  let suspendedOnOppTurn := gOppPrio.activePlayer == ⟨1⟩ && inExile gSusp "Suspend Bear"
  let bearH := handCardNamed gSusp ⟨0⟩ "Grizzly Bears"
  let gCastBear := Idle.settle (mustApply (mustApply gSusp ⟨0⟩ (.cast bearH.id)) ⟨0⟩ .pay) 40
  let castBearOnOppTurn := onBattlefield gCastBear "Grizzly Bears"
  -- (b) Split second on stack blocks suspending creature card even with Teferi (6106):
  let gSs0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) splitSpell ⟨0⟩) suspCreature ⟨0⟩) ⟨0⟩ 4
  let ssH := handCardNamed gSs0 ⟨0⟩ "Split Pause"
  let gSs1 := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssH.id)) ⟨0⟩ .pay
  let sbSs := handCardNamed gSs1 ⟨0⟩ "Suspend Bear"
  let splitBlocksSuspend := isErrFca3 (gSs1.apply ⟨0⟩ (.suspend sbSs.id))
  -- (c) Opponent ⟨1⟩ has Lightning Bolt + own Teferi + Grizzly Bears:
  --     cannot cast Bolt on ⟨0⟩'s turn, cannot cast Bolt in response to a spell on ⟨1⟩'s turn,
  --     and cannot cast Grizzly Bears at instant speed even with ⟨1⟩'s own Teferi (6110 / 6148)!
  let gLock0 := withRedMana (withGreenMana (addToHand (addToHand (addPermanent (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) teferiMageOfZhalfir ⟨1⟩ ⟨1⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨1⟩) ⟨1⟩ 4) ⟨1⟩ 4
  let gLockPrio := mustApply gLock0 ⟨0⟩ .pass
  let oppBolt := handCardNamed gLockPrio ⟨1⟩ "Lightning Bolt"
  let oppBear := handCardNamed gLockPrio ⟨1⟩ "Grizzly Bears"
  let cantBoltOnMyTurn := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBolt.id))
  let cantBearWithOwnTeferi := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBear.id))
  -- On ⟨1⟩'s own main phase with empty stack, ⟨1⟩ CAN cast Bolt; with stack nonempty, ⟨1⟩ CANNOT cast second Bolt!
  let gOppMain := skipTo (skipTo gLock0 .end 80) .precombatMain 80
  let gOppMain := withRedMana (addToHand gOppMain lightningBolt ⟨1⟩) ⟨1⟩ 4
  let b1 := handCardNamed gOppMain ⟨1⟩ "Lightning Bolt"
  let gOppStacked := mustApply (mustApply (mustApply gOppMain ⟨1⟩ (.cast b1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let b2 := handCardNamed gOppStacked ⟨1⟩ "Lightning Bolt"
  let cantRespondOnOwnTurn := isErrFca3 (gOppStacked.apply ⟨1⟩ (.cast b2.id))
  suspendedOnOppTurn && castBearOnOppTurn && splitBlocksSuspend &&
    cantBoltOnMyTurn && cantBearWithOwnTeferi && cantRespondOnOwnTurn

#guard
  -- 6107: Opponent's suspended instant coming off its last time counter on their upkeep CANNOT be cast
  -- while ⟨0⟩ controls Teferi (since the suspend trigger is still on the stack!).
  let suspInst := fromOracle [
    "Suspended Ping",
    "{R}",
    "Instant",
    "Suspended Ping deals 3 damage to any target.",
    "Suspend 1—{R}"
  ]
  let g0 := addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩
  -- Put Suspended Ping exiled with 1 time counter owned by ⟨1⟩, then advance to ⟨1⟩'s upkeep!
  let (g0, exObj) := g0.allocObject suspInst ⟨1⟩ .exile none
  let g0 := g0.recordPutCounters exObj.id .time 1
  let gOppUpk := Idle.settle (skipTo (skipTo g0 .end 80) .precombatMain 80) 40
  -- Last time counter was removed, trigger tried to cast Suspended Ping, Teferi blocked it -> remains in exile & ⟨0⟩ still at 20 life!
  gOppUpk.activePlayer == ⟨1⟩ && (gOppUpk.player ⟨0⟩).life == 20 && inExile gOppUpk "Suspended Ping"

/-! ## `Nyxbloom Ancient` & `Kinnan, Bonder Prodigy` (`6109`, `6133`, `6134`, `6141`, `6151`, `6155`, `6191`) -/

#guard (fcaRuling 6109).comment.contains "triggered mana ability won't be affected by Nyxbloom Ancient"
#guard (fcaRuling 6133).comment.contains "additional mana Kinnan produces won't have any restrictions or riders"
#guard (fcaRuling 6134).comment.contains "triggered mana ability. It doesn't use the stack and can't be responded to"
#guard (fcaRuling 6141).comment.contains "restrictions or riders on the mana it produces, that will apply to all the mana"
#guard (fcaRuling 6151).comment.contains "additional mana is produced by Kinnan, not by the nonland permanent"
#guard (fcaRuling 6155).comment.contains "two Nyxbloom Ancients on the battlefield, you'll get nine times"
#guard (fcaRuling 6191).comment.contains "includes the {T} symbol in its cost"

#guard
  -- 6155 / 6141 / 6191:
  -- (a) One Nyxbloom Ancient triples Forest ({G} -> 3 {G}); two Nyxbloom Ancients produce 9 {G} (6155).
  -- (b) Spend restriction on a tapped mana rock applies to all 3 mana produced with Nyxbloom (6141).
  -- (c) Non-{T} mana ability (Urza tapping an artifact) is NOT tripled by Nyxbloom (6191).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g1 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f1 := namedPermanent g1 "Forest"
  let g1Tap := mustApply g1 ⟨0⟩ (.tapForMana f1.id (.colored .green))
  let oneNyxThree := (g1Tap.player ⟨0⟩).manaPool.green == 3
  -- Two Nyxbloom Ancients -> 9 {G}!
  let g2 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f2 := namedPermanent g2 "Forest"
  let g2Tap := mustApply g2 ⟨0⟩ (.tapForMana f2.id (.colored .green))
  let twoNyxNine := (g2Tap.player ⟨0⟩).manaPool.green == 9
  -- Restricted mana rock with Nyxbloom: all 3 mana keep the creature-only restriction!
  let g3 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let rock := namedPermanent g3 "Creature Rock"
  let g3Tap := mustApply g3 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool3 := (g3Tap.player ⟨0⟩).manaPool
  let allThreeRestricted :=
    pool3.green == 3 &&
    pool3.units.all (fun u => u.restriction.isSome)
  -- Urza's non-{T} mana ability with Nyxbloom: produces only 1 {U}, NOT 3 (6191)!
  let g4 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) urzaLordHighArtificer ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let urzaP := namedPermanent g4 "Urza, Lord High Artificer"
  let rock4 := namedPermanent g4 "Creature Rock"
  let g4Act := mustApply g4 ⟨0⟩ (.activateManaAbility urzaP.id 0 #[.colored .blue] #[rock4.id])
  let urzaNotTripled := (g4Act.player ⟨0⟩).manaPool.blue == 1
  oneNyxThree && twoNyxNine && allThreeRestricted && urzaNotTripled

#guard
  -- CR 106.12b: Nyxbloom Ancient with a mixed `.combination` tap mana ability (`{T}: Add two mana
  -- in any combination of {R} and/or {G}.`):
  -- (a) Direct `.activateManaAbility` with unscaled `#[.colored .red, .colored .green]` adds 3 {R} + 3 {G} (6 total).
  -- (b) `Agent.chooseManaPayment` (via `TapManaChoice.actionMana`) taps the single mixed `.combination` source
  --     once with the unscaled pair, producing the exact 6 mana planned by `ManaSolver` to pay a `{4}{R}{G}` spell!
  let comboRock := fromOracle [
    "Combo Rock",
    "{2}",
    "Artifact",
    "{T}: Add two mana in any combination of {R} and/or {G}."
  ]
  let g0 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) comboRock ⟨0⟩ ⟨0⟩
  let cr0 := namedPermanent g0 "Combo Rock"
  let gManual := mustApply g0 ⟨0⟩ (.activateManaAbility cr0.id 0 #[.colored .red, .colored .green] #[])
  let manualSixOk :=
    (gManual.player ⟨0⟩).manaPool.red == 3 &&
    (gManual.player ⟨0⟩).manaPool.green == 3 &&
    (gManual.player ⟨0⟩).manaPool.total == 6
  -- Now cast Exact Six Spell ({4}{R}{G} = 6 mana!) using ONLY Combo Rock + Nyxbloom via Agent!
  let exactSixSpell := fromOracle [
    "Exact Six Spell",
    "{4}{R}{G}",
    "Sorcery",
    "Scry 1."
  ]
  let gS0 := addToHand g0 exactSixSpell ⟨0⟩
  let spH := handCardNamed gS0 ⟨0⟩ "Exact Six Spell"
  let gS1 := mustApply gS0 ⟨0⟩ (.cast spH.id)
  let act1 := Agent.chooseManaPayment gS1 ⟨0⟩
  let gS2 := match act1 with | some a => mustApply gS1 ⟨0⟩ a | none => gS1
  let pool2 := (gS2.player ⟨0⟩).manaPool
  let agentTappedForSix := pool2.total == 6 && pool2.red ≥ 1 && pool2.green ≥ 1
  let act2 := Agent.chooseManaPayment gS2 ⟨0⟩
  let gS3 := match act2 with | some a => Idle.settle (passBoth (mustApply gS2 ⟨0⟩ a)) 40 | none => gS2
  let agentPaidAndResolved := inGraveyard gS3 ⟨0⟩ "Exact Six Spell"
  manualSixOk && agentTappedForSix && agentPaidAndResolved

#guard
  -- 6109 / 6133 / 6134 / 6151 / 6191:
  -- With BOTH Kinnan and Nyxbloom Ancient on battlefield, tapping Creature Rock ({T}: Add {G}, creature-only):
  -- - Nyxbloom triples Creature Rock's output to 3 restricted {G} (source = Creature Rock).
  -- - Kinnan triggers immediately without using the stack (6134) and adds 1 UNRESTRICTED {G}
  --   whose source is Kinnan (6151, 6133) — NOT tripled by Nyxbloom (6109), total = 4 {G}!
  -- - Tapping a Forest (a land) does NOT trigger Kinnan (still 3 {G}).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent fcaMain3 kinnanBonderProdigy ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let kinnanId := (namedPermanent g0 "Kinnan, Bonder Prodigy").id
  let rock := namedPermanent g0 "Creature Rock"
  let gTapRock := mustApply g0 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool := (gTapRock.player ⟨0⟩).manaPool
  let stackEmpty := gTapRock.stack.isEmpty
  let totalFour := pool.green == 4
  let threeRestricted := (pool.units.filter fun u => u.restriction.isSome && u.source == some rock.id).size == 3
  let oneUnrestrictedFromKinnan := (pool.units.filter fun u => u.restriction.isNone && u.source == some kinnanId).size == 1
  -- Tapping Forest (land) gives only 3 {G} (Kinnan ignores lands).
  let gTapLand := mustApply g0 ⟨0⟩ (.tapForMana (namedPermanent g0 "Forest").id (.colored .green))
  let landOnlyThree := (gTapLand.player ⟨0⟩).manaPool.green == 3
  stackEmpty && totalFour && threeRestricted && oneUnrestrictedFromKinnan && landOnlyThree

/-! ## `Bolas's Citadel` (`6088`, `6089`, `6119`, `6127`, `6186`) -/

#guard (fcaRuling 6088).comment.contains "look at the top card of your library whenever you want"
#guard (fcaRuling 6089).comment.contains "Bolas's Citadel may be one of the permanents you sacrifice to activate its last ability"
#guard (fcaRuling 6119).comment.contains "can't choose to cast it for any alternative costs"
#guard (fcaRuling 6127).comment.contains "Two-Headed Giant game, the last ability of Bolas's Citadel causes the opposing team to lose 20 life"
#guard (fcaRuling 6186).comment.contains "must follow the normal timing permissions and restrictions of the cards you play from your library"

#guard
  -- 6088 / 6119 / 6186:
  -- (a) Play a land (Forest) from top of library for 0 life, obeying land-play limit (second land blocked, 6186).
  -- (b) Cast a spell (Ragavan, MV 1) from top of library paying 1 life instead of mana,
  --     and CANNOT choose Dash (alternative cost) while casting with Citadel's life-payment alternative cost (6119).
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent fcaMain3 bolassCitadel ⟨0⟩ ⟨0⟩) ragavanNimblePilferer ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let top1 := ((g0.player ⟨0⟩).library.back?).get!
  let g1 := mustApply g0 ⟨0⟩ (.playLand top1)
  let playedFirstFree := onBattlefield g1 "Forest" && (g1.player ⟨0⟩).life == 20
  let top2 := ((g1.player ⟨0⟩).library.back?).get!
  let secondLandBlocked := isErrFca3 (g1.apply ⟨0⟩ (.playLand top2))
  -- Now put Ragavan on top and cast it paying 1 life (0 mana!) -> no Dash alternative cost offered!
  let g2 := addToLibraryTop g1 ragavanNimblePilferer ⟨0⟩
  let ragTop := ((g2.player ⟨0⟩).library.back?).get!
  let g3 := mustApply g2 ⟨0⟩ (.cast ragTop)
  let noDashAltOffered := g3.pending != .chooseAlternativeCast ⟨0⟩ .dash
  let g3Paid := if g3.pending == .activateManaAbilities ⟨0⟩ then mustApply g3 ⟨0⟩ .pay else g3
  let g4 := Idle.settle (passBoth g3Paid) 40
  let ragEnteredPaid1Life := onBattlefield g4 "Ragavan, Nimble Pilferer" && (g4.player ⟨0⟩).life == 19
  playedFirstFree && secondLandBlocked && noDashAltOffered && ragEnteredPaid1Life

#guard
  -- 6089 / 6127:
  -- (a) Bolas's Citadel can be sacrificed as one of the 10 nonland permanents to activate its last ability (6089).
  -- (b) In a Two-Headed Giant game, each opponent losing 10 life causes the opposing team to lose 20 total life (6127).
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := addPermanent g2h bolassCitadel ⟨0⟩ ⟨0⟩
  -- Add 9 more nonland permanents (total 10 including Bolas's Citadel itself!).
  let g2h := (List.range 9).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) g2h
  let cit := namedPermanent g2h "Bolas's Citadel"
  let sacIds := (g2h.permanentsOf ⟨0⟩).filter (fun o => !g2h.isLand o) |>.map (·.id)
  let tenIncludingCit := sacIds.size == 10 && sacIds.contains cit.id
  let gAct := mustApply g2h ⟨0⟩ (.activate cit.id 0)
  let gSac := mustApply gAct ⟨0⟩ (.choosePermanents sacIds)
  let gRes := Idle.settle gSac 40
  let oppTeam := gRes.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !gRes.areTeammates ⟨0⟩ pl.id
  let oppTeamLife := oppTeam[0]?.map (fun pl => (gRes.player pl.id).life)
  let citInGy := inGraveyard gRes ⟨0⟩ "Bolas's Citadel"
  tenIncludingCit && citInGy && oppTeamLife == some 10 -- 30 starting 2HG life - 20 = 10!

/-! ## `Atraxa, Grand Unifier` (`6104`) -/

#guard (fcaRuling 6104).comment.contains "artifact creature card could be put into your hand as the artifact card you choose or as the creature card"

#guard
  -- 6104: Reveal top 10 including an Artifact Creature (Traxos, Scourge of Kroog), a Creature (Grizzly Bears),
  -- and an Instant (Lightning Bolt): choosing Traxos as the Artifact AND Grizzly Bears as the Creature
  -- AND Lightning Bolt as the Instant puts all 3 into hand and the remaining 7 on bottom!
  let g0 := addToHand fcaMain3 atraxaGrandUnifier ⟨0⟩
  -- Build a 10-card library: 7 Forests + Traxos (Artifact Creature) + Grizzly Bears (Creature) + Lightning Bolt (Instant).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := (List.range 7).foldl (fun acc _ => addToLibraryTop acc forest ⟨0⟩) g0
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 traxosScourgeOfKroog ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 7
  let atrH := handCardNamed g0 ⟨0⟩ "Atraxa, Grand Unifier"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast atrH.id)) ⟨0⟩ .pay))
  -- Resolve Atraxa ETB -> prompts for each available card type in order: artifact, creature, instant, land!
  -- Step 1 (artifact): pick Traxos!
  let lib0 := (g1.player ⟨0⟩).library.filterMap (g1.findObject? ·)
  let traxId := (lib0.find? (·.name == "Traxos, Scourge of Kroog")).get!.id
  let bearId := (lib0.find? (·.name == "Grizzly Bears")).get!.id
  let boltId := (lib0.find? (·.name == "Lightning Bolt")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[traxId]) -- chosen as Artifact!
  -- Step 2 (creature): pick Grizzly Bears (still eligible because Traxos was taken as Artifact)!
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[bearId])
  -- Step 3 (instant): pick Lightning Bolt!
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[boltId])
  -- Step 4 (land): decline Forest to verify optionality!
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  inHand g5 ⟨0⟩ "Traxos, Scourge of Kroog" &&
    inHand g5 ⟨0⟩ "Grizzly Bears" &&
    inHand g5 ⟨0⟩ "Lightning Bolt" &&
    (g5.handObjects ⟨0⟩).size == 3 &&
    (g5.player ⟨0⟩).library.size == 7

/-! ## `Jodah, the Unifier` (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`) -/

#guard (fcaRuling 6090).comment.contains "resolve before the spell that caused the ability to trigger, even if the original spell was countered"
#guard (fcaRuling 6118).comment.contains "back face is also a nonland card face, you may cast either face, even if the back face isn't legendary"
#guard (fcaRuling 6120).comment.contains "If you choose not to cast the card, it remains in exile. The rest of the cards will be put on the bottom"
#guard (fcaRuling 6123).comment.contains "exile your entire library without exiling a legendary nonland card"
#guard (fcaRuling 6156).comment.contains "If you do not cast it immediately, you don't get to cast it at a later time"
#guard (fcaRuling 6157).comment.contains "If that spell had an {X} in its cost, include the chosen value for X"

#guard
  -- 6090 / 6157 / 6120 / 6156:
  -- (a) Casting a legendary spell with {X} (MV 2 + X = 4) triggers Jodah; even when opponent counters
  --     the original spell, Jodah's trigger resolves first and hits a MV 3 legendary card (Adeline, MV 3 < 4)!
  -- (b) Declining to cast the exiled legendary hit leaves it in exile permanently (not castable later)
  --     and puts the rest of the exiled cards on the bottom of library (6120 / 6156).
  let legX := fromOracle [
    "X Legend",
    "{X}{W}{W}",
    "Legendary Creature — Human",
    "2/2"
  ]
  let g0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) legX ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let g0 := withBlueMana g0 ⟨1⟩ 2
  -- Set library top: Forest, then Adeline (MV 3 < 4).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 adelineResplendentCathar ⟨0⟩) forest ⟨0⟩
  let xCard := handCardNamed g0 ⟨0⟩ "X Legend"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast xCard.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Opponent counters X Legend in response; Jodah's trigger is on stack and resolves!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let xStackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "X Legend"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card xStackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters X Legend), then Jodah trigger resolves and offers Adeline!
  let gTrig := passBoth (passBoth gCounter)
  let offeredAdeline :=
    match gTrig.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.eligible.any fun id => (gTrig.findObject? id).any (·.name == "Adeline, Resplendent Cathar")
    | _ => false
  -- Branch A: accept casting Adeline free!
  let adId := (gTrig.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") |>.get! |>.id
  let gCastAd := Idle.settle (mustApply gTrig ⟨0⟩ (.cast adId)) 40
  let adEntered := onBattlefield gCastAd "Adeline, Resplendent Cathar" && inGraveyard gCastAd ⟨0⟩ "X Legend"
  -- Branch B: decline casting Adeline -> Adeline stays in exile (6120), Forest returns to bottom of library,
  -- and Adeline cannot be cast later (6156)!
  let gDecl := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let adStaysExiled := inExile gDecl "Adeline, Resplendent Cathar" && (gDecl.player ⟨0⟩).library.size == 1
  let adCantCastLater :=
    match (gDecl.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") with
    | some o => isErrFca3 (gDecl.apply ⟨0⟩ (.cast o.id))
    | none => false
  offeredAdeline && adEntered && adStaysExiled && adCantCastLater

#guard
  -- 6118 / 6123:
  -- (a) Exiling an MDFC whose front face is legendary MV 2 and back face is a nonlegendary nonland sorcery:
  --     Jodah lets you cast the back face free (6118)!
  -- (b) Library with NO matching legendary nonland card randomizes the whole library back without looping (6123).
  let mdfcCard := fromOracle [
    "Front Legend",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2",
    "//",
    "Back Bolt",
    "{3}{R}",
    "Sorcery",
    "Back Bolt deals 4 damage to target player."
  ]
  let leg4 := fromOracle ["Four Legend", "{3}{W}", "Legendary Creature — Human", "3/3"]
  let g0 := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mdfcCard ⟨0⟩) forest ⟨0⟩
  let l4H := handCardNamed g0 ⟨0⟩ "Four Legend"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast l4H.id)) ⟨0⟩ .pay)
  let mdfcEx := ((gTrig.zoneObjects .exile).find? (·.name == "Front Legend")).get!
  let gCastBack0 := mustApply gTrig ⟨0⟩ (.castBackFace mdfcEx.id)
  let gCastBack1 := mustApply gCastBack0 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle gCastBack1 40
  let backFaceResolved := (gDone.player ⟨1⟩).life == 16 && onBattlefield gDone "Four Legend"
  -- (b) No match in library (3 Forests) -> library restored to size 3, nothing left in exile (6123)!
  let gMiss := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let gMiss := clearLib3 gMiss ⟨0⟩
  let gMiss := addToLibraryTop (addToLibraryTop (addToLibraryTop gMiss forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let l4M := handCardNamed gMiss ⟨0⟩ "Four Legend"
  let gMissDone := Idle.settle (mustApply (mustApply gMiss ⟨0⟩ (.cast l4M.id)) ⟨0⟩ .pay) 40
  let libraryRestored := (gMissDone.player ⟨0⟩).library.size == 3 && (gMissDone.zoneObjects .exile).isEmpty
  backFaceResolved && libraryRestored

end Mtg.Engine.FcaRulingTests.Part3

-- Merged from FcaOracleTests4.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for command-zone Eminence,
random-opponent / planeswalker damage, graveyard/death pings, combat/main-phase
triggers, non-mana triggered mana production, stadium win counters, stack bounce,
and noncreature cast locks:
- **`Inalla, Archmage Ritualist`** (`6096`, `6098`, `6115`, `6117`, `6140`,
  `6159`, `6163`, `6164`, `6176`): Eminence triggers from command zone and
  battlefield (and on simultaneous ETB with other Wizards); moving battlefield →
  command zone before resolution cancels the intervening-if (CR 400.7); LKI copy
  when the Wizard leaves first; legendary copy triggers before legend rule; copy
  takes copiable values only; `{1}` payable once; token has haste and exiles at
  end step; last ability taps summoning-sick Wizards including Inalla.
- **`Vial Smasher the Fierce`** (`6158`, `6171`, `6172`, `6173`): triggers on
  first spell each turn including opponent's turn; random opponent then choice
  of opponent or their planeswalker with no priority window; countered spell
  uses LKI mana value; Vial Smasher itself / sacrificed as cast cost does not
  trigger.
- **`Syr Konrad, the Grim`** (`6114`, `6126`): simultaneous death with other
  creatures triggers for each; mill/discard/exile-from-graveyard trigger;
  Two-Headed Giant deals 1 damage twice.
- **`Tymna the Weaver`** (`6103`, `6111`, `6187`): pay exact X life or none;
  departed damaged opponent still counted; triggers in extra postcombat main
  phases.
- **`Carpet of Flowers`** (`6149`, `6162`): uses stack (not a mana ability),
  computes X on resolution, allows postcombat trigger if declined or 0 Islands
  in precombat main, and blocks second trigger once mana was added.
- **`Strixhaven Stadium`** (`6078`, `6113`, `6129`, `6152`): `{T}: Add {C}` + 1
  point counter (and 3 `{C}` + 1 counter with Nyxbloom), multiple combat damage
  triggers, 10th counter from `{T}` alone does not cause loss, 10+ on combat
  damage trigger removes all point counters and makes that opponent lose.
- **`Venser, Shaper Savant` & `Dovin's Veto`** (`6081`, `6097`, `6099`, `6105`):
  Venser bounces uncounterable Dovin's Veto, exiles flashback spells, and
  eliminates spell copies; countering Dovin's Veto still resolves extra effects.
- **`Ranger-Captain of Eos`** (`6192`): blocks opponents' noncreature spells
  while still allowing creature spells; opponents may respond and stacked spells
  are unaffected.
-/

namespace Mtg.Engine.FcaRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Inalla, Archmage Ritualist` (`6096`, `6098`, `6115`, `6117`, `6140`, `6159`, `6163`, `6164`, `6176`) -/

#guard (fcaRuling 6096).comment.contains "enters the battlefield at the same time as other Wizards you control"
#guard (fcaRuling 6098).comment.contains "triggered abilities it has will trigger if appropriate before the \"legend rule\""
#guard (fcaRuling 6115).comment.contains "copied creature was copying something else, the token enters the battlefield as whatever that permanent was copying"
#guard (fcaRuling 6117).comment.contains "already left the battlefield by the time the ability resolves, you can still pay {1}"
#guard (fcaRuling 6140).comment.contains "commander is on the battlefield and its eminence ability triggers, but it's put into the command zone before that ability resolves"
#guard (fcaRuling 6159).comment.contains "doesn't copy whether that creature was tapped or untapped, whether it had any counters on it"
#guard (fcaRuling 6163).comment.contains "must be on the battlefield or in the command zone as the trigger event occurs and also as the triggered ability resolves"
#guard (fcaRuling 6164).comment.contains "tap any untapped Wizards you control, including ones you haven't controlled continuously"
#guard (fcaRuling 6176).comment.contains "pay {1} only once each time Inalla's first ability resolves"

#guard
  -- 6163 / 6117 / 6159 / 6176 / 6164:
  -- (a) With Inalla in the command zone, casting a Wizard (with a counter/ETB) triggers Eminence;
  --     even if the Wizard is killed before Eminence resolves (6117), paying {1} (at most once, 6176)
  --     creates a hasty token copy with printed values only (no counters, 6159) that exiles at end step.
  -- (b) On battlefield, Inalla's last ability taps 5 summoning-sick Wizards including Inalla itself (6164).
  let wizDef := fromOracle [
    "Counter Wizard",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 2 life."
  ]
  let (g0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let g0 := everyColor (addToHand (addToHand g0 wizDef ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 6
  let g0 := withRedMana g0 ⟨1⟩ 2
  let wH := handCardNamed g0 ⟨0⟩ "Counter Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wH.id)) ⟨0⟩ .pay)
  -- Put a +1/+1 counter on Counter Wizard and kill it with Lightning Bolt before Inalla's Eminence resolves (6117, 6159)!
  let wizBf := namedPermanent g1 "Counter Wizard"
  let g1 := g1.recordPutCounters wizBf.id .plusOnePlusOne 1
  let g1 := if g1.pending == .chooseTriggerToStack ⟨0⟩ then applyIdle g1 else g1
  -- Pass priority to opp to Bolt Counter Wizard while Eminence is on stack!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let boltH := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gBolted := passBoth (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast boltH.id)) ⟨1⟩ (.target (.permanent wizBf.id))) ⟨1⟩ .pay)
  -- Counter Wizard died! Resolve pending triggers; accept paying {1} for Inalla's Eminence!
  let rec resolveInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => resolveInalla (mustApply g ⟨0⟩ .accept) n
      | .chooseTriggerToStack _ => resolveInalla (applyIdle g) n
      | .none =>
        if g.stack.isEmpty then g
        else resolveInalla (passBoth g) n
      | _ => resolveInalla (applyIdle g) n
  let gAfter := resolveInalla gBolted 20
  let tok? := gAfter.battlefield.find? fun o => o.name == "Counter Wizard" && o.printed.isToken
  let tokOk := tok?.any fun t =>
    gAfter.hasHaste t && t.status.counters.count .plusOnePlusOne == 0
  -- Exactly 1 token created (6176) and both original & token ETB gained 2+2 = 4 life (20 -> 24)!
  let oneTokAndLife := (gAfter.battlefield.filter (·.name == "Counter Wizard")).size == 1 && (gAfter.player ⟨0⟩).life == 24
  -- At end step, token is exiled!
  let gEnd := Idle.settle (skipTo gAfter .end 80) 40
  let tokExiled := !onBattlefield gEnd "Counter Wizard"
  -- (b) Tapping 5 summoning-sick Wizards including Inalla itself (6164):
  let gTap0 := addPermanent fcaMain4 inallaArchmageRitualist ⟨0⟩ ⟨0⟩
  let gTap0 := (List.range 4).foldl (fun acc _ => addPermanent acc wizDef ⟨0⟩ ⟨0⟩) gTap0
  let inallaBf := namedPermanent gTap0 "Inalla, Archmage Ritualist"
  let wizIds := (gTap0.permanentsOf ⟨0⟩).filter (fun o => gTap0.hasSubtype o .wizard) |>.map (·.id)
  let gTap1 := mustApply gTap0 ⟨0⟩ (.activate inallaBf.id 0)
  let gTap2 := mustApply gTap1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gTap3 := Idle.settle (mustApply gTap2 ⟨0⟩ (.choosePermanents wizIds)) 40
  let oppLost7 := (gTap3.player ⟨1⟩).life == 13
  tokOk && oneTokAndLife && tokExiled && oppLost7

#guard
  -- 6140 / 6098 / 6096:
  -- (a) CR 400.7 (6140): Inalla on battlefield triggers Eminence, then Inalla moves to command zone
  --     before Eminence resolves -> intervening-if fails, NO prompt / NO token created!
  -- (b) Legend rule (6098): copying a legendary Wizard with ETB triggers its ETB before legend rule removes one!
  let legWiz := fromOracle [
    "Legend Wizard",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]
  -- (a) Battlefield -> command zone fizzles Eminence (6140):
  let (g0, inallaBf) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let g0 := everyColor (addToHand g0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH := handCardNamed g0 ⟨0⟩ "Legend Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lwH.id)) ⟨0⟩ .pay)
  -- Move Inalla from battlefield to command zone BEFORE Eminence resolves!
  let (gMoved, _) := g1.move inallaBf.id .command none
  let gMovedRes := Idle.settle gMoved 40
  -- Original Legend Wizard triggered once (+3 life -> 23), Eminence did nothing (NOT 26 life, no token!).
  let fizzledOnZoneChange := (gMovedRes.player ⟨0⟩).life == 23 &&
    (gMovedRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (b) With Inalla staying in command zone, copying Legend Wizard triggers its ETB (+3 more life -> 26)
  --     even though legend rule puts one copy into the graveyard (6098)!
  let (gL0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let gL0 := everyColor (addToHand gL0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH2 := handCardNamed gL0 ⟨0⟩ "Legend Wizard"
  let gL1 := passBoth (mustApply (mustApply gL0 ⟨0⟩ (.cast lwH2.id)) ⟨0⟩ .pay)
  let rec acceptInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => acceptInalla (mustApply g ⟨0⟩ .accept) n
      | .none => if g.stack.isEmpty then g else acceptInalla (passBoth g) n
      | _ => acceptInalla (applyIdle g) n
  let gLRes := acceptInalla gL1 30
  let legRuleAndEtb := (gLRes.player ⟨0⟩).life == 26 &&
    (gLRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (c) Simultaneous ETB of Inalla + another Wizard triggers Inalla's Eminence (6096):
  let gSim0 := fcaMain4.withBatch none fun g =>
    let (g, _) := g.move (g.allocObject inallaArchmageRitualist ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    let (g, _) := g.move (g.allocObject legWiz ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    g
  let gSim1 := gSim0.receivePriority ⟨0⟩
  let simTriggered := gSim1.stack.size >= 2 || gSim1.pending == .chooseTriggerToStack ⟨0⟩
  fizzledOnZoneChange && legRuleAndEtb && simTriggered

/-! ## `Vial Smasher the Fierce` (`6158`, `6171`, `6172`, `6173`) -/

#guard (fcaRuling 6158).comment.contains "No player may take any actions between the damage recipient being chosen and the damage being dealt"
#guard (fcaRuling 6171).comment.contains "If that spell is Vial Smasher itself, Vial Smasher's ability can't trigger"
#guard (fcaRuling 6172).comment.contains "use that spell's mana value as it last existed on the stack"
#guard (fcaRuling 6173).comment.contains "triggers when you cast your first spell each turn, regardless of whose turn it is"

#guard
  -- 6158 / 6171 / 6172 / 6173:
  -- (a) Casting Vial Smasher itself does NOT trigger Vial Smasher (6171).
  -- (b) Casting a spell (MV 4) on opponent's turn triggers Vial Smasher (6173); even when countered,
  --     Vial Smasher uses LKI MV 4 (6172) and lets controller choose opponent vs their planeswalker (6158)!
  let testPw := fromOracle ["Opp Walker", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 5"]
  let inst4 := fromOracle ["Four Instant", "{3}{R}", "Instant", "Scry 1."]
  -- (a) Cast Vial Smasher itself -> opp stays at 20 life!
  let gSelf := everyColor (addToHand fcaMain4 vialSmasherTheFierce ⟨0⟩) ⟨0⟩ 6
  let vsH := handCardNamed gSelf ⟨0⟩ "Vial Smasher the Fierce"
  let gSelfDone := Idle.settle (passBoth (mustApply (mustApply gSelf ⟨0⟩ (.cast vsH.id)) ⟨0⟩ .pay)) 40
  let noSelfTrigger := onBattlefield gSelfDone "Vial Smasher the Fierce" && (gSelfDone.player ⟨1⟩).life == 20
  -- (b) On opponent's turn with Vial Smasher on battlefield and Opp Walker controlled by ⟨1⟩:
  --     ⟨0⟩ casts Four Instant (MV 4), ⟨1⟩ counters it with Counterspell -> Vial Smasher resolves,
  --     prompts for damage recipient (0 = opponent ⟨1⟩, 1 = Opp Walker), choosing 1 deals 4 loyalty damage to Opp Walker!
  let gOpp := skipTo (skipTo (enterPermanent (addPermanent fcaMain4 vialSmasherTheFierce ⟨0⟩ ⟨0⟩) testPw ⟨1⟩) .end 80) .precombatMain 80
  let gOpp := everyColor (addToHand (addToHand gOpp inst4 ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let gOpp := withBlueMana gOpp ⟨1⟩ 2
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let i4H := handCardNamed gOppPrio ⟨0⟩ "Four Instant"
  let gCast := mustApply (mustApply gOppPrio ⟨0⟩ (.cast i4H.id)) ⟨0⟩ .pay
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let i4StackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "Four Instant"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card i4StackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters Four Instant), then resolve Vial Smasher's trigger -> prompts damageRecipient!
  let gChoice := passBoth (passBoth gCounter)
  let isRecipientPrompt :=
    match gChoice.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.damageRecipient cands ..)) => cands.size == 2
    | _ => false
  -- Choose mode 1 (Opp Walker) -> deals 4 damage immediately (loyalty 5 -> 1) without priority!
  let gHitPw := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 40
  let pwLoyalty1 := (namedPermanent gHitPw "Opp Walker").status.counters.count .loyalty == 1
  -- Choosing mode 0 instead deals 4 damage to opponent ⟨1⟩ (life 20 -> 16)!
  let gHitPlayer := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 40
  let playerLife16 := (gHitPlayer.player ⟨1⟩).life == 16
  noSelfTrigger && isRecipientPrompt && pwLoyalty1 && playerLife16

/-! ## `Syr Konrad, the Grim` (`6114`, `6126`) -/

#guard (fcaRuling 6114).comment.contains "one or more creatures die at the same time as Syr Konrad, its first ability triggers for each of those creatures"
#guard (fcaRuling 6126).comment.contains "Two-Headed Giant game, Syr Konrad's first ability causes it to deal 1 damage twice"

#guard
  -- 6114 / 6126:
  -- (a) Wrath destroying Syr Konrad + 2 other creatures triggers Syr Konrad twice (opp loses 2 life, 6114).
  -- (b) Milling a creature card into graveyard triggers Syr Konrad (non-battlefield -> graveyard).
  -- (c) In Two-Headed Giant, a creature dying triggers Syr Konrad dealing 1 damage to each of 2 opponents = 2 total (6126)!
  let wrath := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) wrath ⟨0⟩) ⟨0⟩ 6
  let wrH := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let gWrath := Idle.settle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wrH.id)) ⟨0⟩ .pay)) 40
  let simDeaths2 := (gWrath.player ⟨1⟩).life == 18
  -- Mill via Syr Konrad's {1}{B} activated ability (mill a creature card -> triggers Syr Konrad for 1 damage!):
  let gMill0 := withBlackMana (addToLibraryTop (addToLibraryTop (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 4
  let skBf := namedPermanent gMill0 "Syr Konrad, the Grim"
  let gMill := Idle.settle (mustApply (mustApply gMill0 ⟨0⟩ (.activate skBf.id 0)) ⟨0⟩ .pay) 40
  let millTrigger1 := (gMill.player ⟨1⟩).life == 19
  -- Two-Headed Giant (6126): destroy Grizzly Bears -> opposing team loses 2 total life (30 -> 28)!
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := withRedMana (addToHand (addPermanent (addPermanent g2h syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let sh2h := handCardNamed g2h ⟨0⟩ "Shock"
  let b2h := namedPermanent g2h "Grizzly Bears"
  let g2hDone := Idle.settle (mustApply (mustApply (mustApply g2h ⟨0⟩ (.cast sh2h.id)) ⟨0⟩ (.target (.permanent b2h.id))) ⟨0⟩ .pay) 40
  let oppTeam := g2hDone.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !g2hDone.areTeammates ⟨0⟩ pl.id
  let twoHgLost2 := oppTeam[0]?.map (fun pl => (g2hDone.player pl.id).life) == some 28
  simDeaths2 && millTrigger1 && twoHgLost2

/-! ## `Tymna the Weaver` (`6103`, `6111`, `6187`) -/

#guard (fcaRuling 6103).comment.contains "dealt combat damage and subsequently lost the game, Tymna's triggered ability counts that player"
#guard (fcaRuling 6111).comment.contains "triggers at the beginning of each of these postcombat main phases"
#guard (fcaRuling 6187).comment.contains "pay exactly X life or none"

#guard
  -- 6103 / 6187 / 6111:
  -- In a 3-player game, ⟨0⟩ deals combat damage to BOTH opponents ⟨1⟩ and ⟨2⟩, and ⟨1⟩ loses the game
  -- (concedes) before postcombat main. At beginning of postcombat main, Tymna counts BOTH opponents (X = 2):
  -- accepting pays exactly 2 life (not 1) and draws 2 cards (6103 / 6187); declining pays 0 and draws 0!
  let g3p := emptyHand (skipTo miniThreePlayer .precombatMain 40) ⟨0⟩
  let g3p := readyCreaturesFca4 (addPermanent (addPermanent (addPermanent g3p tymnaTheWeaver ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g3p := addToLibraryTop (addToLibraryTop g3p forest ⟨0⟩) mountain ⟨0⟩
  let gAtk := skipToPending g3p .declareAttackers 40
  let bId := (namedPermanent gAtk "Grizzly Bears").id
  let hId := (namedPermanent gAtk "Hill Giant").id
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bId, hId] (each := #[some ⟨1⟩, some ⟨2⟩]))
  let gAfterDmg := skipTo gDecl .endOfCombat 80
  -- ⟨1⟩ leaves the game before postcombat main!
  let gLeft := mustApply gAfterDmg ⟨1⟩ .concede
  let gPost := skipTo gLeft .postcombatMain 40
  -- Resolve Tymna trigger -> offers paying 2 life to draw 2 cards!
  let gPrompt := passBoth gPost
  -- Accept -> pays 2 life (20 -> 18) and draws 2 cards!
  let gAcc := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let accPaid2Drew2 := (gAcc.player ⟨0⟩).life == 18 && (gAcc.handObjects ⟨0⟩).size == 2
  -- Decline -> pays 0 life (20) and draws 0 cards!
  let gDec := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let decPaid0Drew0 := (gDec.player ⟨0⟩).life == 20 && (gDec.handObjects ⟨0⟩).size == 0
  accPaid2Drew2 && decPaid0Drew0

/-! ## `Carpet of Flowers` (`6149`, `6162`) -/

#guard (fcaRuling 6149).comment.contains "ability is not a mana ability. It uses the stack and can be responded to"
#guard (fcaRuling 6162).comment.contains "value of X is calculated only once, as the ability resolves"

#guard
  -- 6149 / 6162:
  -- Carpet of Flowers triggers at beginning of precombat main using the stack (6149);
  -- if declined in precombat main (no mana added), it STILL triggers in postcombat main!
  -- Once mana IS added (2 blue for 2 Islands controlled by opp, 6162), it won't trigger again in postcombat main!
  let g0 := addPermanent (addPermanent (addPermanent fcaMain4 carpetOfFlowers ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  -- Advance to ⟨0⟩'s Turn 3 precombat main phase!
  let gOppTurn := skipTo (skipTo g0 .end 80) .precombatMain 80
  let gNextMain0 := skipTo (skipTo gOppTurn .end 80) .precombatMain 80
  let gNextMain :=
    match gNextMain0.pending with
    | .chooseTargets _ => mustApply gNextMain0 ⟨0⟩ (.target (.player ⟨1⟩))
    | _ => gNextMain0
  -- Trigger is on the stack (uses the stack, 6149)!
  let usesStack := gNextMain0.activePlayer == ⟨0⟩ && !gNextMain.stack.isEmpty
  -- Branch A: decline in precombat main -> still triggers in postcombat main!
  let gDeclPre := Idle.settle (mustApply (passBoth gNextMain) ⟨0⟩ .decline) 40
  let gPostAfterDecl := skipTo gDeclPre .postcombatMain 80
  let triggersAgainAfterDecl := !gPostAfterDecl.stack.isEmpty || gPostAfterDecl.pending == .chooseTargets ⟨0⟩
  -- Branch B: accept in precombat main (choosing blue -> adds {U}{U} for 2 Islands!) -> does NOT trigger in postcombat main!
  let gAcc0 := mustApply (passBoth gNextMain) ⟨0⟩ .accept
  let gAcc1 :=
    match gAcc0.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption _) => mustApply gAcc0 ⟨0⟩ (.chooseMode 1) -- Blue
    | _ => gAcc0
  let gAccPre := Idle.settle gAcc1 40
  let addedTwoBlue := (gAccPre.player ⟨0⟩).manaPool.blue == 2
  let gPostAfterAdd := skipTo gAccPre .postcombatMain 80
  let noSecondTriggerAfterAdd := gPostAfterAdd.stack.isEmpty && gPostAfterAdd.pending == .none
  usesStack && triggersAgainAfterDecl && addedTwoBlue && noSecondTriggerAfterAdd

/-! ## `Strixhaven Stadium` (`6078`, `6113`, `6129`, `6152`) -/

#guard (fcaRuling 6078).comment.contains "\"That player\" refers to the opponent who was dealt damage"
#guard (fcaRuling 6113).comment.contains "multiple creatures deal combat damage to you or an opponent at the same time"
#guard (fcaRuling 6129).comment.contains "because the counters are removed, it is difficult"
#guard (fcaRuling 6152).comment.contains "if you add the tenth point counter some other way, no one will lose the game"

#guard
  -- 6078 / 6113 / 6152:
  -- (a) Reaching 10 point counters via {T}: Add {C} (and Nyxbloom triples to {C}{C}{C} while adding only 1 counter!)
  --     does NOT cause anyone to lose the game (6152).
  -- (b) When a creature deals combat damage to opponent ⟨1⟩ with 9 counters on Stadium, Stadium reaches 10,
  --     removes all 10 counters, and THAT opponent ⟨1⟩ loses the game (6078)!
  let g0 := addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩
  let st0 := namedPermanent g0 "Strixhaven Stadium"
  let g0 := g0.recordPutCounters st0.id .point 9
  -- Tap Stadium -> produces 3 {C} (Nyxbloom) + 10th point counter -> game is NOT over (6152)!
  let gTap := mustApply g0 ⟨0⟩ (.activateManaAbility st0.id 0 #[.colorless] #[])
  let tapAdds3And10thNoLoss :=
    (gTap.player ⟨0⟩).manaPool.colorless == 3 &&
    (namedPermanent gTap "Strixhaven Stadium").status.counters.count .point == 10 &&
    !gTap.over
  -- Now test combat damage with 9 point counters: Grizzly Bears deals combat damage to ⟨1⟩ -> 10th counter -> ⟨1⟩ loses!
  let gC0 := readyCreaturesFca4 (addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let stC := namedPermanent gC0 "Strixhaven Stadium"
  let gC0 := gC0.recordPutCounters stC.id .point 9
  let bear := namedPermanent gC0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending gC0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id])
  let rec runUntilOverOrPost (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      if g.over || g.step == .postcombatMain then g
      else runUntilOverOrPost (applyIdle g) n
  let gDone := runUntilOverOrPost gAtk 80
  let oppLost := gDone.over && gDone.stillInGame ⟨0⟩ && !gDone.stillInGame ⟨1⟩ &&
    (namedPermanent gDone "Strixhaven Stadium").status.counters.count .point == 0
  tapAdds3And10thNoLoss && oppLost

/-! ## `Venser, Shaper Savant` & `Dovin's Veto` (`6081`, `6097`, `6099`, `6105`) -/

#guard (fcaRuling 6081).comment.contains "Dovin's Veto won't be countered, but any additional effects of the countering spell or ability will still happen"
#guard (fcaRuling 6097).comment.contains "spell cast with flashback, that spell will be exiled instead"
#guard (fcaRuling 6099).comment.contains "copy of a spell is returned to its owner's hand, it's moved there, then it will cease to exist"
#guard (fcaRuling 6105).comment.contains "works even against a spell that can't be countered"

#guard
  -- 6081 / 6105:
  -- (a) Countering Dovin's Veto with a counterspell that also draws a card does NOT counter Dovin's Veto,
  --     but the extra draw effect still happens (6081).
  -- (b) Flashing in Venser, Shaper Savant in response to Dovin's Veto returns Dovin's Veto to hand (6105)!
  let counterAndDraw := fromOracle [
    "Counter Draw",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]
  -- (a) Dovin's Veto targeting Shock; ⟨0⟩ casts Counter Draw targeting Dovin's Veto -> draws a card,
  --     Dovin's Veto STILL resolves and counters Shock!
  let g0 := everyColor (addToLibraryTop (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) counterAndDraw ⟨0⟩) dovinsVeto ⟨1⟩) forest ⟨0⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let shH := handCardNamed g0 ⟨0⟩ "Shock"
  let gS1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shH.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shStackId := (gS1.stack.back?).get!.objectId
  let gS2 := mustApply gS1 ⟨0⟩ .pass
  let dvH := handCardNamed gS2 ⟨1⟩ "Dovin's Veto"
  let gS3 := mustApply (mustApply (mustApply gS2 ⟨1⟩ (.cast dvH.id)) ⟨1⟩ (.target (.card shStackId))) ⟨1⟩ .pay
  let dvStackId := (gS3.stack.back?).get!.objectId
  let gS4 := mustApply gS3 ⟨1⟩ .pass
  let cdH := handCardNamed gS4 ⟨0⟩ "Counter Draw"
  let gS5 := Idle.settle (mustApply (mustApply (mustApply gS4 ⟨0⟩ (.cast cdH.id)) ⟨0⟩ (.target (.card dvStackId))) ⟨0⟩ .pay) 40
  let drewCardAndShockCountered := inHand gS5 ⟨0⟩ "Forest" && (gS5.player ⟨1⟩).life == 20
  -- (b) Venser bounces Dovin's Veto off the stack -> Shock resolves and deals 2 damage to ⟨1⟩ (6105)!
  let gV0 := everyColor (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) venserShaperSavant ⟨0⟩) dovinsVeto ⟨1⟩) ⟨0⟩ 6
  let gV0 := everyColor gV0 ⟨1⟩ 6
  let shV := handCardNamed gV0 ⟨0⟩ "Shock"
  let gV1 := mustApply (mustApply (mustApply gV0 ⟨0⟩ (.cast shV.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shVId := (gV1.stack.back?).get!.objectId
  let gV2 := mustApply gV1 ⟨0⟩ .pass
  let dvV := handCardNamed gV2 ⟨1⟩ "Dovin's Veto"
  let gV3 := mustApply (mustApply (mustApply gV2 ⟨1⟩ (.cast dvV.id)) ⟨1⟩ (.target (.card shVId))) ⟨1⟩ .pay
  let dvVId := (gV3.stack.back?).get!.objectId
  let gV4 := mustApply gV3 ⟨1⟩ .pass
  let venH := handCardNamed gV4 ⟨0⟩ "Venser, Shaper Savant"
  let gV5 := passBoth (mustApply (mustApply gV4 ⟨0⟩ (.cast venH.id)) ⟨0⟩ .pay)
  let gV6 := Idle.settle (mustApply gV5 ⟨0⟩ (.target (.card dvVId))) 40
  let bouncedVetoShockResolved := inHand gV6 ⟨1⟩ "Dovin's Veto" && (gV6.player ⟨1⟩).life == 18
  drewCardAndShockCountered && bouncedVetoShockResolved

#guard
  -- 6097: Venser bouncing a spell cast with Flashback exiles it instead of returning it to hand!
  let fbSpell := fromOracle [
    "Flash Ping",
    "{R}",
    "Sorcery",
    "Flash Ping deals 2 damage to target player.",
    "Flashback {1}{R}"
  ]
  let g0 := everyColor (addToHand (addToGraveyard fcaMain4 fbSpell ⟨0⟩) venserShaperSavant ⟨1⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let fbG := namedGraveyardCard g0 ⟨0⟩ "Flash Ping"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fbG.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fbStackId := (g1.stack.back?).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let venH := handCardNamed g2 ⟨1⟩ "Venser, Shaper Savant"
  let g3 := passBoth (mustApply (mustApply g2 ⟨1⟩ (.cast venH.id)) ⟨1⟩ .pay)
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.card fbStackId))) 40
  inExile g4 "Flash Ping" && !inHand g4 ⟨0⟩ "Flash Ping" && (g4.player ⟨1⟩).life == 20

/-! ## `Ranger-Captain of Eos` (`6192`) -/

#guard (fcaRuling 6192).comment.contains "Your opponents may cast spells in response to the last ability of Ranger-Captain of Eos"

#guard
  -- 6192: Sacrificing Ranger-Captain of Eos lets opponents respond with an instant (Shock still resolves!),
  -- then after the ability resolves, opponents CANNOT cast noncreature spells (Lightning Bolt) this turn
  -- while they STILL CAN cast creature spells (if they have flash / on their turn)!
  let flashBear := fromOracle ["Flash Bear", "{1}{G}", "Creature — Bear", "2/2", "Flash"]
  let g0 := everyColor (addToHand (addToHand (addToHand (addPermanent fcaMain4 rangerCaptainOfEos ⟨0⟩ ⟨0⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) flashBear ⟨1⟩) ⟨1⟩ 6
  let rc := namedPermanent g0 "Ranger-Captain of Eos"
  let gAct := mustApply g0 ⟨0⟩ (.activate rc.id 0)
  let gP1 := mustApply gAct ⟨0⟩ .pass
  -- Opponent responds with Shock before Ranger-Captain's ability resolves (6192)!
  let shH := handCardNamed gP1 ⟨1⟩ "Shock"
  let gResp := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast shH.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let shockResolved := (gResp.player ⟨0⟩).life == 18
  -- Now Ranger-Captain's ability has resolved! Pass priority to ⟨1⟩:
  let gAfterP1 := mustApply gResp ⟨0⟩ .pass
  let boltH := handCardNamed gAfterP1 ⟨1⟩ "Lightning Bolt"
  let fbH := handCardNamed gAfterP1 ⟨1⟩ "Flash Bear"
  let noncreatureBlocked := isErrFca4 (gAfterP1.apply ⟨1⟩ (.cast boltH.id))
  let creatureAllowed := (gAfterP1.apply ⟨1⟩ (.cast fbH.id)).isOk
  shockResolved && noncreatureBlocked && creatureAllowed

end Mtg.Engine.FcaRulingTests.Part4
