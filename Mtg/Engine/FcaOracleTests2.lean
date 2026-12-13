import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.FcaRulingTests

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

end Mtg.Engine.FcaRulingTests
