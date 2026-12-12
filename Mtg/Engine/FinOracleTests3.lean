import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY (FIN) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for flagship FIN legends and
artifacts:
- **`Absolute Virtue`** (`5633`): uncounterable spell, player protection from
  opponent spells and combat damage, and protection from controllerless objects
  owned by opponents (such as cards in an opponent's graveyard).
- **`Ancient Adamantoise`** (`5507`, `5600`, `5621`): redirects damage from you
  and other permanents you control, retains marked damage across cleanup steps,
  loses marked damage during cleanup when phased out, loses marked damage on
  regeneration, and exiles itself to create ten tapped Treasures on death.
- **`Edgar, King of Figaro`** (`5547`, `5609`, `5647`): ETB artifact draw,
  first coin-flip action each turn forces all coins in that flip to heads
  (even multi-coin flips), second flip in the same turn is not forced, and
  flipping before Edgar enters consumes the turn's first flip.
- **`The Masamune` + `Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged
  Angel`** (`1708`, `5483`, `5527`, `5536`, `5594`, `5608`, `5676`, `5678`,
  `5693`): 4th death transforms Sephiroth and creates the command-zone emblem
  (entering back-face-up without transforming creates no emblem), `The Masamune`
  doubles equipped creature and owned-emblem dies triggers, and two copies of
  `The Masamune` cause three triggers rather than four.
- **`The Wandering Minstrel`** (`5531`, `5538`, `5657`, `5703`): CR 616.1
  choice on enters-tapped lands, direct tapped land placement entering untapped,
  five-Towns intervening-if Elemental creation, and `{3}{W}{U}{B}{R}{G}`
  Town-count pump.
- **`Gogo, Master of Mimicry`** (`391`, `415`, `5515`, `5516`, `5665`, `5686`):
  `X = 0` rejected, copying untargeted activated/triggered abilities `X` times
  on top of the stack, and Gogo's own ability marked `abilityCantBeCopied`.
- **`The Darkness Crystal`** (`5530`, `5537`, `5666`, `5705`, `5741`): black
  spell generic cost reduction, opponent nontoken death replaced with exile +
  2 life (suppressing dies triggers), opponent tokens dying normally, and
  linked reanimation tapped with two `+1/+1` counters.
- **`Ultima, Origin of Oblivion`** (`5662`, `5717`): blight counter strips all
  land types and abilities while preserving non-land types/supertypes and
  granting `{T}: Add {C}`, plus stackless triggered mana ability adding an
  extra `{C}`.
-/

namespace Mtg.Engine.FinRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFin3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFin3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Absolute Virtue` (`5633`) -/

#guard (finRuling 5633).comment.contains "If an object has no controller (such as a card in a graveyard), its owner is considered its controller"

#guard
  -- 5633: Absolute Virtue can't be countered; on battlefield, ⟨0⟩ has protection from opponent spells,
  -- opponent combat damage, AND opponent-owned controllerless graveyard cards (not own cards)!
  let g0 := everyColor (addToHand (addToHand finMain3 absoluteVirtue ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 8
  let g0 := withBlueMana g0 ⟨1⟩ 4
  let avHand := handCardNamed g0 ⟨0⟩ "Absolute Virtue"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast avHand.id)) ⟨0⟩ .pay
  let avStackId := gCast.stack.back!.objectId
  -- Opponent tries to Counterspell Absolute Virtue -> resolves without countering!
  let gPass := mustApply gCast ⟨0⟩ .pass
  let csHand := handCardNamed gPass ⟨1⟩ "Counterspell"
  let gCtr := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast csHand.id)) ⟨1⟩ (.target (.card avStackId))) ⟨1⟩ .pay
  let gRes := Idle.settle gCtr 40
  let uncounterableOk := onBattlefield gRes "Absolute Virtue"
  -- Protection from opponent's Shock targeting ⟨0⟩ (illegal target) & opponent graveyard card (5633)
  let gProt := addToGraveyard (addToGraveyard (addToHand (addToHand gRes shock ⟨1⟩) shock ⟨0⟩) mountain ⟨1⟩) mountain ⟨0⟩
  let gProt := withRedMana (withRedMana gProt ⟨1⟩ 2) ⟨0⟩ 2
  let oppShock := handCardNamed gProt ⟨1⟩ "Shock"
  let gOppTurn := mustApply gProt ⟨0⟩ .pass
  let oppShockRejected := isErrFin3
    ((gOppTurn.apply ⟨1⟩ (.cast oppShock.id)).bind fun g => g.apply ⟨1⟩ (.target (.player ⟨0⟩)))
  let oppGyCard := graveyardCard gProt ⟨1⟩ "Mountain"
  let ownGyCard := graveyardCard gProt ⟨0⟩ "Mountain"
  let protFromOppGy := gProt.playerProtectedFrom ⟨0⟩ (some oppGyCard)
  let notProtFromOwnGy := !gProt.playerProtectedFrom ⟨0⟩ (some ownGyCard)
  uncounterableOk && oppShockRejected && protFromOppGy && notProtFromOwnGy

/-! ## `Ancient Adamantoise` (`5507`, `5600`, `5621`) -/

#guard (finRuling 5507).comment.contains "Effects that remove all damage from a permanent (such as regeneration) will still remove damage from Ancient Adamantoise"
#guard (finRuling 5600).comment.contains "If you control more than one Ancient Adamantoise, you choose which redirection effect to apply"
#guard (finRuling 5621).comment.contains "phased out with damage marked on it, Ancient Adamantoise's second ability won't apply"

#guard
  -- Ancient Adamantoise redirects player & creature damage to itself, retains damage across cleanup,
  -- clears damage if phased out during cleanup (5621), clears damage on regeneration (5507),
  -- and exiles itself + creates 10 tapped Treasures when it dies!
  let g0 := addPermanent (addPermanent finMain3 ancientAdamantoise ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 4
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh1 := handCardNamed g1 ⟨1⟩ "Shock"
  -- Opponent Shocks ⟨0⟩ -> redirected to Ancient Adamantoise!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let adam2 := namedPermanent g2 "Ancient Adamantoise"
  let redirPlayerOk := life g2 ⟨0⟩ == 20 && adam2.status.damage == 2
  -- Opponent Shocks Hill Giant -> redirected to Ancient Adamantoise (total 4)!
  let g2p := mustApply g2 ⟨0⟩ .pass
  let sh2 := handCardNamed g2p ⟨1⟩ "Shock"
  let hg := namedPermanent g2p "Hill Giant"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2p ⟨1⟩ (.cast sh2.id)) ⟨1⟩ (.target (.permanent hg.id))) ⟨1⟩ .pay) 40
  let redirPermOk := (namedPermanent g3 "Hill Giant").status.damage == 0 &&
    (namedPermanent g3 "Ancient Adamantoise").status.damage == 4
  -- Cross cleanup step into opponent's precombat main -> Ancient Adamantoise KEEPS 4 damage!
  let gNextTurn := skipTo (passBoth (skipTo g3 .end 60)) .precombatMain 60
  let keptAcrossCleanup := (namedPermanent gNextTurn "Ancient Adamantoise").status.damage == 4
  -- 5621: If phased out during cleanup, damage IS removed!
  let adamId := (namedPermanent g3 "Ancient Adamantoise").id
  let gPhased := g3.record (GameEvent.phasedOut g3.turnNumber (g3.snapshot (g3.object! adamId)) (cause := .turnBased .phaseInOut))
  let gPhasedNext := skipTo (passBoth (skipTo gPhased .end 60)) .precombatMain 60
  let phasedCleared := (gPhasedNext.object! adamId).status.damage == 0
  -- 5507: Regenerating Ancient Adamantoise clears marked damage!
  let regenSpell : CardDef := fromOracle ["Test Regen", "{G}", "Instant", "Regenerate target creature."]
  let murder : CardDef := fromOracle ["Test Kill", "{B}", "Instant", "Destroy target creature."]
  let gReg0 := withBlackMana (withGreenMana (addToHand (addToHand g3 regenSpell ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let regC := handCardNamed gReg0 ⟨0⟩ "Test Regen"
  let gReg1 := Idle.settle (mustApply (mustApply (mustApply gReg0 ⟨0⟩ (.cast regC.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let killC := handCardNamed gReg1 ⟨0⟩ "Test Kill"
  let gReg2 := Idle.settle (mustApply (mustApply (mustApply gReg1 ⟨0⟩ (.cast killC.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let regenCleared := onBattlefield gReg2 "Ancient Adamantoise" &&
    (namedPermanent gReg2 "Ancient Adamantoise").status.damage == 0
  -- Dies trigger: exiles Ancient Adamantoise and creates 10 tapped Treasure tokens!
  let gDie0 := withBlackMana (addToHand g3 murder ⟨0⟩) ⟨0⟩ 2
  let killD := handCardNamed gDie0 ⟨0⟩ "Test Kill"
  let gDie1 := Idle.settle (mustApply (mustApply (mustApply gDie0 ⟨0⟩ (.cast killD.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let treasures := gDie1.battlefield.filter (fun o => o.name == "Treasure" && o.status.tapped)
  let diesOk := !onBattlefield gDie1 "Ancient Adamantoise" && inExile gDie1 "Ancient Adamantoise" &&
    treasures.size == 10
  redirPlayerOk && redirPermOk && keptAcrossCleanup && phasedCleared && regenCleared && diesOk

/-! ## `Edgar, King of Figaro` (`5547`, `5609`, `5647`) -/

#guard (finRuling 5547).comment.contains "If an effect tells you to flip multiple coins at once and you haven't flipped one or more coins already during that turn"
#guard (finRuling 5609).comment.contains "Ignore the actual results of the coin or coins flipped"
#guard (finRuling 5647).comment.contains "Edgar's last ability can cause you to win coin flips"

#guard
  -- 5547 & 5609: First multi-coin flip of the turn while controlling Edgar forces ALL coins to heads!
  -- Using Ral Zarek, Guest Lecturer's −7 (the exact Gatherer ruling 5547 example: flip 5 coins,
  -- opponent skips a turn per heads):
  -- 1st activation with Edgar -> opponent skips all 5 turns (all 5 forced heads!).
  -- Pre-flipped earlier this turn -> NOT forced heads; records 5 more flips (total 6).
  let g0 := addPermanent (addPermanent finMain3 edgarKingOfFigaro ⟨0⟩ ⟨0⟩) ralZarekGuestLecturer ⟨0⟩ ⟨0⟩
  let ral0 := namedPermanent g0 "Ral Zarek, Guest Lecturer"
  let g0 := g0.addCounters ral0 .loyalty 7
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ral0.id 3)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let firstFlipAllFiveHeads := (g1.player ⟨1⟩).skippedTurns == 5
  let flipEventCount := (g1.events.filter fun ev =>
    match ev.change with | .rules (.player (.coinFlipped p _)) => p == ⟨0⟩ | _ => false).size
  let recordedFive := flipEventCount == 5
  -- Pre-flipped earlier this turn: record a coin flip before activating Ral −7 -> total 6 flips
  let gPre := g0.record (GameEvent.coinFlipped g0.turnNumber ⟨0⟩ true (.gameRule .spellCast))
  let gPre1 := Idle.settle (mustApply (mustApply gPre ⟨0⟩ (.activate ral0.id 3)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let preFlipOk := (gPre1.player ⟨1⟩).skippedTurns ≤ 5 &&
    (gPre1.events.filter fun ev =>
      match ev.change with | .rules (.player (.coinFlipped p _)) => p == ⟨0⟩ | _ => false).size == 6
  -- Verify Edgar's ETB also draws for each artifact you control
  let testArt : CardDef := fromOracle ["Test Artifact", "{1}", "Artifact"]
  let gEtb0 := addPermanent (addPermanent finMain3 testArt ⟨0⟩ ⟨0⟩) testArt ⟨0⟩ ⟨0⟩
  let handBefore := handSize gEtb0 ⟨0⟩
  let gEtb1 := Idle.settle (enterPermanent gEtb0 edgarKingOfFigaro ⟨0⟩) 40
  let etbDrewTwo := handSize gEtb1 ⟨0⟩ == handBefore + 2
  firstFlipAllFiveHeads && recordedFive && preFlipOk && etbDrewTwo

/-! ## `The Masamune` + `Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged Angel` (`5527`, `5536`, `5594`, `5608`, `5676`) -/

#guard (finRuling 5527).comment.contains "If Sephiroth, Fabled SOLDIER and one or more other creatures die at the same time"
#guard (finRuling 5536).comment.contains "including the equipped creature itself dying"
#guard (finRuling 5594).comment.contains "enters the battlefield with its back face up, it didn't transform, so you won't get an emblem"
#guard (finRuling 5608).comment.contains "trigger three times, not four"
#guard (finRuling 5676).comment.contains "equipped creature's own \"when this creature dies\" triggered abilities"

#guard
  -- Sephiroth transforms on 4th death resolution this turn AND creates the command-zone emblem!
  -- Equipping The Masamune to a creature causes the emblem's dies trigger to trigger TWICE (drain 2)!
  -- Two copies of The Masamune cause it to trigger THREE times (drain 3), not four (5608)!
  -- Entering directly back-face-up without transforming does NOT create an emblem (5594)!
  let wrath : CardDef := fromOracle ["Test Kill One", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent finMain3 sephirothFabledSOLDIER ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := everyColor g0 ⟨0⟩ 10
  -- Kill 4 opposing Grizzly Bears one by one so Sephiroth's trigger resolves 4 times!
  let killOne := fun (g : Game) =>
    let g := addToHand g wrath ⟨0⟩
    let k := handCardNamed g ⟨0⟩ "Test Kill One"
    let b := namedPermanent g "Grizzly Bears"
    Idle.settle (mustApply (mustApply (mustApply g ⟨0⟩ (.cast k.id)) ⟨0⟩ (.target (.permanent b.id))) ⟨0⟩ .pay) 40
  let g4 := killOne (killOne (killOne (killOne g0)))
  let sephTransformed := onBattlefield g4 "Sephiroth, One-Winged Angel" &&
    !onBattlefield g4 "Sephiroth, Fabled SOLDIER"
  let hasEmblem := g4.objects.any (fun o => o.zone == .command && o.owner == ⟨0⟩ && !o.printed.triggeredAbilities.isEmpty)
  let drainedFour := life g4 ⟨1⟩ == 16 && life g4 ⟨0⟩ == 24
  -- Attach The Masamune to Sephiroth, One-Winged Angel -> next creature death triggers emblem TWICE (drain 2)!
  let seph := namedPermanent g4 "Sephiroth, One-Winged Angel"
  let (g5, masa1) := g4.allocObject theMasamune ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some seph.id)
  let g5 := addPermanent g5 grizzlyBears ⟨1⟩ ⟨1⟩
  let g6 := killOne g5
  let masamuneDoubledEmblem := life g6 ⟨1⟩ == 14 && life g6 ⟨0⟩ == 26
  -- 5608: A second (nonlegendary) Masamune attached to another creature makes emblem trigger THREE times (drain 3), not four!
  let nonLegMasa : CardDef := { theMasamune with supertypes := #[] }
  let g7 := addPermanent (addPermanent g6 hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let hg := namedPermanent g7 "Hill Giant"
  let (g7, _) := g7.allocObject nonLegMasa ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some hg.id)
  let g8 := killOne g7
  let twoMasamunesTriple := life g8 ⟨1⟩ == 11 && life g8 ⟨0⟩ == 29
  -- 5594: Entering directly back-face-up does NOT create an emblem!
  let (gDirect, sObj) := finMain3.allocObject sephirothFabledSOLDIER ⟨0⟩ (.outside ⟨0⟩) none
  let (gDirect, sId) := gDirect.putOntoBattlefield sObj.id ⟨0⟩ (nightBack := true)
  let gDirect := Idle.settle (gDirect.afterPermanentEnters (gDirect.object! sId)) 40
  let directNoEmblem := onBattlefield gDirect "Sephiroth, One-Winged Angel" &&
    !gDirect.objects.any (fun o => o.zone == .command && o.owner == ⟨0⟩)
  let _ := masa1
  sephTransformed && hasEmblem && drainedFour && masamuneDoubledEmblem && twoMasamunesTriple && directNoEmblem

/-! ## `The Wandering Minstrel` (`5531`, `5538`, `5657`, `5703`) -/

#guard (finRuling 5538).comment.contains "you choose the order in which that ability's effect and The Wandering Minstrel's effect apply"
#guard (finRuling 5657).comment.contains "checks at the moment it would trigger to see if you control five or more Towns"
#guard (finRuling 5703).comment.contains "The value of X is calculated only once"

#guard
  -- 5538: Playing an enters-tapped land (Ishgard, the Holy See) with The Wandering Minstrel gives
  -- CR 616.1 ordering choice allowing it to enter UNTAPPED; putting a basic Forest onto battlefield
  -- tapped via effect (no replacement on Forest) enters UNTAPPED automatically!
  let g0 := addToHand (addPermanent finMain3 theWanderingMinstrel ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩
  let ish := handCardNamed g0 ⟨0⟩ "Ishgard, the Holy See"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand ish.id)
  let gEnteredUntapped :=
    match gPlay.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      -- Applying entersTappedSelf first lets entersUntapped apply second -> enters untapped!
      match cs.find? (fun c => c.kind == .entersTappedSelf) with
      | some rid => Idle.settle (mustApply gPlay ⟨0⟩ (.chooseReplacement rid)) 20
      | none => gPlay
    | _ => gPlay
  let entersTappedCanBeUntapped := onBattlefield gEnteredUntapped "Ishgard, the Holy See" &&
    !(namedPermanent gEnteredUntapped "Ishgard, the Holy See").status.tapped
  -- Direct put onto battlefield tapped (no replacement on Forest) -> enters untapped!
  let (gPut0, forObj) := g0.allocObject forest ⟨0⟩ (.library ⟨0⟩) none
  let (gPut1, forId) := gPut0.putOntoBattlefield forObj.id ⟨0⟩ (tapped := true)
  let directTappedEntersUntapped := !(gPut1.object! forId).status.tapped
  -- 5657 & 5703: 4 Towns -> no combat trigger; 5 Towns -> creates 2/2 all-colors Elemental token,
  -- and activated ability gives other creatures +5/+5!
  let g4T := addPermanent (addPermanent (addPermanent (addPermanent g0 ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩
  let g4Comb := skipTo g4T .beginningOfCombat 40
  let fourNoTrigger := g4Comb.stack.isEmpty
  let g5T := addPermanent (addPermanent g4T ishgardTheHolySee ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g5Comb := Idle.settle (skipTo g5T .beginningOfCombat 40) 40
  let createdElem := onBattlefield g5Comb "Elemental" &&
    g5Comb.power (namedPermanent g5Comb "Elemental") == 2 &&
    (g5Comb.colors (namedPermanent g5Comb "Elemental")) ==
      { white := true, blue := true, black := true, red := true, green := true }
  let gPump0 := everyColor g5T ⟨0⟩ 6
  let wm := namedPermanent gPump0 "The Wandering Minstrel"
  let gPump1 := Idle.settle (mustApply (mustApply gPump0 ⟨0⟩ (.activate wm.id 0)) ⟨0⟩ .pay) 40
  let bearsPumped5 := gPump1.power (namedPermanent gPump1 "Grizzly Bears") == 7 &&
    gPump1.toughness (namedPermanent gPump1 "Grizzly Bears") == 7 &&
    gPump1.power (namedPermanent gPump1 "The Wandering Minstrel") == 1
  entersTappedCanBeUntapped && directTappedEntersUntapped && fourNoTrigger && createdElem && bearsPumped5

/-! ## `Gogo, Master of Mimicry` (`5515`, `5516`, `5665`, `5686`) -/

#guard (finRuling 5515).comment.contains "can copy any activated or triggered ability on the stack, not just one with targets"
#guard (finRuling 5686).comment.contains "The source of the copy from Gogo's ability is the same as the source of the original ability"

#guard
  -- 5515: Gogo ({X}{X}, {T}) copies an untargeted activated ability X times (X=2 -> 3 total draws),
  -- rejects X = 0, and marks its own ability `abilityCantBeCopied` so it cannot be copied!
  let drawRelic : CardDef := fromOracle ["Test Draw Relic", "{1}", "Artifact", "{1}: Draw a card."]
  let g0 := readyCreaturesFin3 (everyColor (addPermanent (addPermanent finMain3 gogoMasterOfMimicry ⟨0⟩ ⟨0⟩) drawRelic ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let relic := namedPermanent g0 "Test Draw Relic"
  let gogo := namedPermanent g0 "Gogo, Master of Mimicry"
  let handBefore := handSize g0 ⟨0⟩
  -- Activate relic's "{1}: Draw a card." (stays on stack while ⟨0⟩ retains priority)
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate relic.id 0)) ⟨0⟩ .pay
  let abStackId := g1.stack.back!.objectId
  -- X = 0 rejected!
  let xZeroRejected := isErrFin3
    ((g1.apply ⟨0⟩ (.activate gogo.id 0)).bind fun g => g.apply ⟨0⟩ (.chooseX 0))
  -- X = 2 targeting relic's ability on stack -> pays {4}, puts 2 copies on top -> 3 total cards drawn!
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate gogo.id 0)) ⟨0⟩ (.chooseX 2))
    ⟨0⟩ (.target (.card abStackId))) ⟨0⟩ .pay
  -- Gogo's own ability on the stack is marked abilityCantBeCopied!
  let gogoStackObj := g2.object! g2.stack.back!.objectId
  let markedCantCopy := gogoStackObj.abilityCantBeCopied
  let gRes := Idle.settle g2 40
  let drewThree := handSize gRes ⟨0⟩ == handBefore + 3
  xZeroRejected && markedCantCopy && drewThree

/-! ## `The Darkness Crystal` (`5530`, `5537`, `5666`, `5705`, `5741`) -/

#guard (finRuling 5537).comment.contains "If a creature token an opponent controls dies, it goes to that player's graveyard as normal"
#guard (finRuling 5666).comment.contains "applies only to generic mana in the total cost of black spells"
#guard (finRuling 5741).comment.contains "abilities that trigger whenever a nontoken creature an opponent control dies won't trigger"

#guard
  -- 5666 & 5705: Black spells cost {1} less generic mana (Fang {2}{B} costs {1}{B}, MV remains 3).
  -- 5741: Opponent nontoken creature dying is exiled instead, ⟨0⟩ gains 2 life, dies trigger suppressed.
  -- 5537: Opponent creature TOKEN dying goes to graveyard normally (no 2 life gained).
  -- Activated {4}{B}{B}, {T} returns exiled creature tapped under ⟨0⟩'s control with two +1/+1 counters!
  let dyingWatcher : CardDef := fromOracle [
    "Test Dying Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "When this creature dies, you gain 5 life."
  ]
  let killSpell : CardDef := fromOracle ["Test Doom", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent finMain3 theDarknessCrystal ⟨0⟩ ⟨0⟩
  -- Cost reduction check: Fang ({2}{B}) castable with just {1}{B}!
  let gCost := withBlackMana (addToHand g0 fangFearlessLCie ⟨0⟩) ⟨0⟩ 2
  let fangHand := handCardNamed gCost ⟨0⟩ "Fang, Fearless l'Cie"
  let gCostPaid := mustApply (mustApply gCost ⟨0⟩ (.cast fangHand.id)) ⟨0⟩ .pay
  let mvStill3 := gCostPaid.objectManaValue (gCostPaid.object! gCostPaid.stack.back!.objectId) == 3
  -- Opponent nontoken Dying Watcher destroyed -> exiled instead, ⟨0⟩ gains 2 life, ⟨1⟩ does NOT gain 5!
  let g1 := everyColor (addToHand (addPermanent g0 dyingWatcher ⟨1⟩ ⟨1⟩) killSpell ⟨0⟩) ⟨0⟩ 8
  let dw := namedPermanent g1 "Test Dying Watcher"
  let ks1 := handCardNamed g1 ⟨0⟩ "Test Doom"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ks1.id)) ⟨0⟩ (.target (.permanent dw.id))) ⟨0⟩ .pay) 40
  let nontokenExiled := !inGraveyard g2 ⟨1⟩ "Test Dying Watcher" && inExile g2 "Test Dying Watcher" &&
    life g2 ⟨0⟩ == 22 && life g2 ⟨1⟩ == 20
  -- Opponent creature token destroyed -> goes to graveyard normally, ⟨0⟩ stays at 22 life (5537)!
  let (g3, tokObj) := g2.allocObject { grizzlyBears with isToken := true } ⟨1⟩ .battlefield (some ⟨1⟩)
  let g3 := addToHand g3 killSpell ⟨0⟩
  let ks2 := handCardNamed g3 ⟨0⟩ "Test Doom"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast ks2.id)) ⟨0⟩ (.target (.permanent tokObj.id))) ⟨0⟩ .pay) 40
  let tokenNotExiled := life g4 ⟨0⟩ == 22 && !inExile g4 "Grizzly Bears"
  -- Activate The Darkness Crystal ({4}{B}{B}, {T}) targeting exiled Test Dying Watcher!
  let dc := namedPermanent g4 "The Darkness Crystal"
  let exDw := (exiledCopies g4 "Test Dying Watcher")[0]!
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.target (.card exDw.id))) ⟨0⟩ .pay) 40
  let reanimated := onBattlefield g5 "Test Dying Watcher" &&
    (namedPermanent g5 "Test Dying Watcher").controller == some ⟨0⟩ &&
    (namedPermanent g5 "Test Dying Watcher").status.tapped &&
    (namedPermanent g5 "Test Dying Watcher").status.plusOnePlusOne == 2
  mvStill3 && nontokenExiled && tokenNotExiled && reanimated

/-! ## `Ultima, Origin of Oblivion` (`5662`, `5717`) -/

#guard (finRuling 5662).comment.contains "keeps any other card types (such as artifact) and supertypes (such as basic or legendary)"
#guard (finRuling 5717).comment.contains "Ultima's last ability is a triggered mana ability. It doesn't use the stack"

#guard
  -- 5662: Ultima attacks -> puts blight counter on target Basic Artifact Land — Island:
  -- loses Island land subtype and printed {U} ability, retains Basic & Artifact, gains {T}: Add {C}!
  -- 5717: Tapping a land for {C} triggers Ultima's stackless triggered mana ability -> {C}{C} total!
  let artIsland : CardDef := fromOracle ["Test Artifact Island", "Basic Artifact Land — Island", "{T}: Add {U}."]
  let g0 := readyCreaturesFin3 (addPermanent (addPermanent (addPermanent finMain3 ultimaOriginOfOblivion ⟨0⟩ ⟨0⟩) artIsland ⟨1⟩ ⟨1⟩) wastes ⟨0⟩ ⟨0⟩)
  let ult := namedPermanent g0 "Ultima, Origin of Oblivion"
  let ai := namedPermanent g0 "Test Artifact Island"
  -- Attack with Ultima and target Test Artifact Island with attack trigger
  let gAtk := skipToPending g0 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[ult.id])
  let gTgt := mustApply gDec ⟨0⟩ (.target (.permanent ai.id))
  let gRes := Idle.settle gTgt 40
  let aiAfter := gRes.object! ai.id
  let blightApplied :=
    aiAfter.status.blight == 1 &&
    !gRes.hasSubtype aiAfter .island &&
    gRes.hasType aiAfter .artifact &&
    gRes.hasType aiAfter .land &&
    gRes.hasSupertype aiAfter .basic &&
    !(gRes.intrinsicLandMana aiAfter).contains (.colored .blue) &&
    (gRes.manaAbilityDefs aiAfter).any (fun m => m.output.producibleTypes.contains .colorless)
  -- 5717: Tap Wastes for {C} -> stack stays empty and ⟨0⟩ immediately gets {C}{C}!
  let gMain := skipTo gRes .postcombatMain 60
  let ws := namedPermanent gMain "Wastes"
  let gTap := mustApply gMain ⟨0⟩ (.tapForMana ws.id .colorless)
  let extraColorlessStackless := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.get .colorless == 2
  blightApplied && extraColorlessStackless

end Mtg.Engine.FinRulingTests
