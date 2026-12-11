import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5358–5420`.
-/

namespace Mtg.Engine.EocRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 5358–5372 — Mayhem Devil, Korvold, Wastes, God-Eternal Bontu, Scouring Swarm, Juri, Long-Range Sensor, Lux Artillery, Moraug, Multani, Pentad Prism -/

#guard (eocRuling 5358).comment.contains "If you sacrifice Mayhem Devil, its ability triggers"
#guard (eocRuling 5359).comment.contains "Korvold's last ability will resolve before that spell or ability"
#guard (eocRuling 5360).comment.contains "you can attack with Korvold. You won't sacrifice anything"
#guard (eocRuling 5361).comment.contains "Wastes must be in your card pool"
#guard (eocRuling 5362).comment.contains "exiled as you leave the game"
#guard (eocRuling 5363).comment.contains "will enter as a copy of whatever Scouring Swarm is copying"
#guard (eocRuling 5364).comment.contains "Juri's first ability doesn't allow you to sacrifice any permanents"
#guard (eocRuling 5365).comment.contains "Korvold's last ability is a triggered ability, not an activated ability"
#guard (eocRuling 5366).comment.contains "Long-Range Sensor's first ability will trigger once for each player you attack"
#guard (eocRuling 5367).comment.contains "check if there are thirty or more counters among artifacts and creatures you control"
#guard (eocRuling 5368).comment.contains "Mayhem Devil itself doesn't allow any player to sacrifice any permanents"
#guard (eocRuling 5369).comment.contains "counts times that creature attacked before Moraug was on the battlefield"
#guard (eocRuling 5370).comment.contains "The first time a creature attacks in a turn, the +1/+0 bonus will apply"
#guard (eocRuling 5371).comment.contains "In all other zones, it's a 0/0 creature card"
#guard (eocRuling 5372).comment.contains "Once Pentad Prism has run out of charge counters, it remains on the battlefield"

#guard
  -- 5367: Lux Artillery end-step trigger requires ≥ 30 counters among artifacts and creatures you control
  -- (intervening-if: does not trigger at 29, triggers and deals 10 damage to each opponent at 30!)
  let g29 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b29 := namedPermanent g29 "Grizzly Bears"
  let g29 := g29.addCounters b29 .plusOnePlusOne 29
  let g29End := Idle.settle (skipTo g29 .end 40) 40
  let noTriggerAt29 := life g29End ⟨1⟩ == 20
  let g30 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b30 := namedPermanent g30 "Grizzly Bears"
  let g30 := g30.addCounters b30 .plusOnePlusOne 30
  let g30End := Idle.settle (skipTo g30 .end 40) 40
  let dealtTenAt30 := life g30End ⟨1⟩ == 10
  noTriggerAt29 && dealtTenAt30

#guard
  -- 5370: Moraug grants +1/+0 on the creature's very first attack (deals 3 combat damage for 2/2 Grizzly Bears)!
  let g0 := addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  let g2 := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers #[b1.id])) .postcombatMain 60
  life g2 ⟨1⟩ == 17

/-! ## 5373–5396 — Emry, Oracle of Mul Daya, Scouring Swarm, Steel Overseer, Sunburst, Swan Song, Szarel, Mycosynth Gardens, Uurg, Crystalline Crawler, Hearthhull, Gaze of Granite, Harrow, Patrolling Peacemaker, Formless Genesis, Uthros Research Craft, Moraug postcombat -/

#guard (eocRuling 5373).comment.contains "opponents can't try to change by how much Emry's cost is reduced"
#guard (eocRuling 5374).comment.contains "Oracle of Mul Daya doesn't change the times when you can play a land card"
#guard (eocRuling 5375).comment.contains "counts the number of land cards in your graveyard as it resolves"
#guard (eocRuling 5376).comment.contains "including Steel Overseer"
#guard (eocRuling 5377).comment.contains "Sunburst checks what mana was actually spent to cast the spell"
#guard (eocRuling 5378).comment.contains "Sunburst checks what mana was actually spent to cast the spell"
#guard (eocRuling 5379).comment.contains "Swan Song can target a spell that can't be countered"
#guard (eocRuling 5380).comment.contains "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"
#guard (eocRuling 5381).comment.contains "doesn't change the times when you can play those land cards"
#guard (eocRuling 5382).comment.contains "copies exactly what was printed on the original artifact"
#guard (eocRuling 5383).comment.contains "works in all zones, not just on the battlefield"
#guard (eocRuling 5384).comment.contains "Colorless is not a color"
#guard (eocRuling 5385).comment.contains "reduces only the generic mana in Emry's cost"
#guard (eocRuling 5386).comment.contains "cumulative with similar effects"
#guard (eocRuling 5387).comment.contains "mana value of a creature token is 0"
#guard (eocRuling 5388).comment.contains "sacrifice of a land is part of the cost of casting Harrow"
#guard (eocRuling 5389).comment.contains "doesn't have to have resolved yet or at all"
#guard (eocRuling 5390).comment.contains "subtype Shapeshifter that appears on the type line"
#guard (eocRuling 5391).comment.contains "token copy will have Scouring Swarm's abilities"
#guard (eocRuling 5392).comment.contains "doesn't copy whether Scouring Swarm is tapped or untapped"
#guard (eocRuling 5393).comment.contains "resolves before the spell that caused it to trigger"
#guard (eocRuling 5394).comment.contains "do not count toward your normal one land you can play each turn"
#guard (eocRuling 5395).comment.contains "value of X is determined only once, as Formless Genesis resolves"
#guard (eocRuling 5396).comment.contains "There won't be an additional main phase after the additional combat phase"

#guard
  -- 5396: Moraug landfall twice during postcombat main phase → TWO consecutive extra combat phases
  -- (untapping creatures at the start of each!), followed directly by the end step (no extra main phase)!
  let g0 := addPermanent (addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) oracleOfMulDaya ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  -- Advance to postcombat main phase (skipping regular combat)
  let g1 := skipTo g0 .postcombatMain 60
  let mtn := handCardNamed g1 ⟨0⟩ "Mountain"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand mtn.id)) 40
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand fr.id)) 40
  -- First extra combat: Bears attacks (+1/+0 → 3 damage, opponent at 17)
  let g4 := skipToPending g3 .declareAttackers 40
  let b4 := namedPermanent g4 "Grizzly Bears"
  let g5 := mustApply g4 ⟨0⟩ (.declareAttackers #[b4.id])
  -- Second extra combat immediately follows: Bears untaps and attacks again (+2/+0 → 4 damage, opponent at 13)!
  let g6 := skipToPending g5 .declareAttackers 60
  let b6 := namedPermanent g6 "Grizzly Bears"
  let untappedForSecond := !b6.status.tapped
  let g7 := mustApply g6 ⟨0⟩ (.declareAttackers #[b6.id])
  -- After second extra combat ends, turn goes straight to `.end` (no postcombat main phase)!
  let g8 := skipTo g7 .end 60
  untappedForSecond && g8.step == .end && life g8 ⟨1⟩ == 13

/-! ## 5397–5420 — Etherium Sculptor, Multani, Emry, Deepglow Skate, Wastes, Eumidian Wastewaker, Formless Genesis, Oracle of Mul Daya, Golem Foundry, World Breaker, Myriad Landscape, Soul of Windgrace, Mayhem Devil, Mountain Valley, Loamcrafter Faun, Sprouting Goblin, Exploration Broodship, Evendo Brushrazer -/

#guard (eocRuling 5397).comment.contains "reduce only the generic portion of the artifact spell's total cost"
#guard (eocRuling 5398).comment.contains "doesn't change the mana cost or mana value of an artifact spell"
#guard (eocRuling 5399).comment.contains "Land cards in your graveyard can't be returned this way"
#guard (eocRuling 5400).comment.contains "mana value of the spell remains unchanged"
#guard (eocRuling 5401).comment.contains "put another counter on it for each counter it already has"
#guard (eocRuling 5402).comment.contains "Wastes is not a land type"
#guard (eocRuling 5403).comment.contains "If one of those players can't discard a card (such as by having no cards in hand), that player must sacrifice a permanent"
#guard (eocRuling 5404).comment.contains "You may use the retrace ability to cast it again"
#guard (eocRuling 5405).comment.contains "reveal each one before you draw it"
#guard (eocRuling 5406).comment.contains "Golem Foundry's first ability triggers and goes on the stack on top of it"
#guard (eocRuling 5407).comment.contains "activate the last ability only if World Breaker is in your graveyard"
#guard (eocRuling 5408).comment.contains "choose no targets if you don't want to double the counters"
#guard (eocRuling 5409).comment.contains "choose not to copy anything"
#guard (eocRuling 5410).comment.contains "choose to find one basic land card with Myriad Landscape's last ability"
#guard (eocRuling 5411).comment.contains "choose the land card as the triggered ability resolves"
#guard (eocRuling 5412).comment.contains "You control Mayhem Devil's triggered ability and choose the target"
#guard (eocRuling 5413).comment.contains "do not have to find a mountain or forest card"
#guard (eocRuling 5414).comment.contains "a second \"reflexive\" ability triggers when you discard one or more land cards this way"
#guard (eocRuling 5415).comment.contains "activate Soul of Windgrace's last ability even if it's already tapped"
#guard (eocRuling 5416).comment.contains "search for any land card with one of the basic land types, even if that land isn't a basic land"
#guard (eocRuling 5417).comment.contains "must follow the normal timing permissions and restrictions for the target artifact card"
#guard (eocRuling 5418).comment.contains "pay all costs and follow all timing rules for cards cast with the permission granted by Exploration Broodship"
#guard (eocRuling 5419).comment.contains "pay all costs and follow all timing rules for cards played with the permission granted by Evendo Brushrazer"
#guard (eocRuling 5420).comment.contains "Only count the cards that are land cards in the graveyard. If a player sacrifices a land token, you won't draw a card for it"

#guard
  -- 5402 & 5410: Myriad Landscape can find 1 Wastes (basic land, no land type),
  -- rejects 2 Wastes (do not share a land type!), and accepts 2 Forests!
  let g0 := everyColor (addPermanent eocMain3 myriadLandscape ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 wastes ⟨0⟩) wastes ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let ml := namedPermanent g0 "Myriad Landscape"
  let idx := abIdx g0 ml "search your library"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate ml.id idx)) ⟨0⟩ .pay)
  let lib := (g1.player ⟨0⟩).library
  let wastesIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Wastes")
  let forestIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Forest")
  let rejectTwoWastes := isErr3 (g1.apply ⟨0⟩ (.choosePermanents (wastesIds.extract 0 2)))
  let gOneWaste := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (wastesIds.extract 0 1))) 40
  let okOneWaste := onBattlefield gOneWaste "Wastes"
  let gTwoForests := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (forestIds.extract 0 2))) 40
  let okTwoForests := (gTwoForests.battlefield.filter (fun o => gTwoForests.name o == "Forest")).size == 2
  rejectTwoWastes && okOneWaste && okTwoForests

#guard
  -- 5403 & 5420: Eumidian Wastewaker — player 0 discards a Forest card (counts!),
  -- defending player has empty hand so is forced to sacrifice a permanent (land token does NOT count as a land card!)
  let landTok : CardDef := { forest with name := "Forest Token", isToken := true }
  let g0 := addPermanent (addPermanent (addToHand eocMain3 forest ⟨0⟩) eumidianWastewaker ⟨0⟩ ⟨0⟩)
    landTok ⟨1⟩ ⟨1⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let ew := namedPermanent g1 "Eumidian Wastewaker"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ew.id])
  let g3 := passBoth g2
  -- Player 0 chooses to discard Forest from hand
  let frHand := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[frHand.id])
  -- Player 1 has empty hand → must sacrifice Forest Token
  let tok1 := namedPermanent g4 "Forest Token"
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[tok1.id])) 40
  -- Player 0 draws ONLY 1 card (for the Forest card, NOT for the Forest Token)!
  handSize g5 ⟨0⟩ == 1 && !onBattlefield g5 "Forest Token"

#guard
  -- 5414: Loamcrafter Faun — discarding 2 land cards queues reflexive trigger targeting up to 2
  -- nonland permanent cards in your graveyard and returns them to hand!
  let g0 := everyColor (addToHand (addToHand (addToHand eocMain3 loamcrafterFaun ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) solRing ⟨0⟩
  let lf := handCardNamed g0 ⟨0⟩ "Loamcrafter Faun"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lf.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  -- Discard both Forest and Mountain
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let mt := handCardNamed g2 ⟨0⟩ "Mountain"
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id, mt.id])
  -- Reflexive trigger asks for up to 2 target nonland permanent cards in graveyard
  let gbGy := namedGraveyardCard g3 ⟨0⟩ "Grizzly Bears"
  let srGy := namedGraveyardCard g3 ⟨0⟩ "Sol Ring"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.targets #[.card gbGy.id, .card srGy.id])) 40
  inHand g4 ⟨0⟩ "Grizzly Bears" && inHand g4 ⟨0⟩ "Sol Ring"

#guard
  -- 5418: Exploration Broodship (at 8+ charge counters) — once during each of your turns, cast a
  -- permanent spell from your graveyard by sacrificing a land as an additional cost (not active below 8
  -- counters, cannot cast instants/sorceries this way, and cannot cast a second permanent spell same turn).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eocMain3 explorationBroodship ⟨0⟩ ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) shock ⟨0⟩
  let eb0 := namedPermanent g0 "Exploration Broodship"
  let g7 := g0.addCounters eb0 .charge 7
  let cantCastAt7 := isErr3 (g7.apply ⟨0⟩ (.cast (namedGraveyardCard g7 ⟨0⟩ "Grizzly Bears").id))
  let g8 := g7.addCounters eb0 .charge 1
  let shGy := namedGraveyardCard g8 ⟨0⟩ "Shock"
  let gbGy := namedGraveyardCard g8 ⟨0⟩ "Grizzly Bears"
  let cantCastInstant := isErr3 (g8.apply ⟨0⟩ (.cast shGy.id))
  -- Cast Grizzly Bears from graveyard, sacrificing Forest
  let g1 := mustApply g8 ⟨0⟩ (.cast gbGy.id)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let fr := namedPermanent g2 "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 40
  let castFirst := onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Forest"
  -- Second graveyard permanent cast same turn is rejected!
  let hgGy := namedGraveyardCard g3 ⟨0⟩ "Hill Giant"
  let cantCastSecond := isErr3 (g3.apply ⟨0⟩ (.cast hgGy.id))
  cantCastAt7 && cantCastInstant && castFirst && cantCastSecond

#guard
  -- 5419: Evendo Brushrazer — sacrificing a nontoken permanent exiles top card of library,
  -- and lets you play that land card from exile during your main phase!
  let g0 := addToLibraryTop (addPermanent (addPermanent eocMain3 evendoBrushrazer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle ((g0.sacrificeToGraveyard gb "sac bears").receivePriority ⟨0⟩) 40
  let exiledLand? := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Forest")
  match exiledLand? with
  | none => false
  | some exLand =>
    let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exLand.id)) 40
    onBattlefield g2 "Forest"

end Mtg.Engine.EocRulingTests
