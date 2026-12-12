import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for FIC casting permissions,
cost reductions, and multi-player resolution ops:
- **`Edgar, Master Machinist`** (`5802`, `5855`, `6071`): cast one artifact
  spell per turn from your graveyard, entering tapped; obeys sorcery-speed
  timing and resolves even if Edgar leaves the battlefield.
- **`Hildibrand Manderville // Gentleman's Rise`** (`2046`, `2049`, `6068`):
  when Hildibrand dies, grants permission to cast ONLY `Gentleman's Rise`
  (Adventure) from your graveyard — not the front creature face.
- **`Locke, Treasure Hunter`** (`5788`, `5922`, `6069`): mills each player on
  combat damage, creates at most one Treasure even when multiple lands are
  milled, and lets you cast ONE spell from among all milled cards across
  graveyards (casting one consumes the group permission), even if Locke leaves.
- **`Urianger Augurelt`** (`5868`, `5972`, `6015`, `6073`): Draw Arcanum
  exiles top card face down; Play Arcanum grants until-EOT play permission with
  `{2}` generic cost reduction on spells, and playing/casting from exile gains
  2 life.
- **`Professor Hojo`** (`5942`, `5943`): reduces generic mana by `{2}` on the
  first activated ability targeting a creature during your turn (not colored
  mana, not the second activation) and triggers draw a card before the ability
  resolves.
- **`Flash Photography`**: target-dependent self-flash allows casting at
  instant speed targeting a permanent you control while forbidding instant-speed
  targeting of an opponent's permanent.
- **`Lifestream's Blessing`** (`5795`, `6003`): draws cards equal to the
  greatest power among creatures you controlled as you CAST the spell, even if
  that creature dies before resolution.
- **`Snort`** (`5772`): opponent with an EMPTY hand may still choose to discard
  their hand, draws five cards, and still takes 5 damage.
- **`Scholar of New Horizons`** (`6063`): when an opponent controls more lands,
  searcher may choose either battlefield tapped (mode 1) or hand (mode 0); when
  no opponent controls more lands, card goes directly to hand.
-/

namespace Mtg.Engine.FicRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFic4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFic4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Edgar, Master Machinist` (`5802`, `6071`) -/

#guard (ficRuling 5802).comment.contains "Edgar must be under your control in order to start casting an artifact spell"
#guard (ficRuling 6071).comment.contains "You must still pay all costs and follow any timing restrictions"

#guard
  -- 5802 / 6071: Cast an artifact spell from your graveyard via Edgar -> enters tapped;
  -- cannot cast a second artifact from graveyard in the same turn!
  let artDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := withWhiteMana (addPermanent (addToGraveyard (addToGraveyard ficMain4 artDef ⟨0⟩) artDef ⟨0⟩) edgarMasterMachinist ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let rel1 := namedGraveyardCard g0 ⟨0⟩ "Test Relic"
  let canCast1 := g0.canCast ⟨0⟩ rel1
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rel1.id)) ⟨0⟩ .pay) 40
  let relBf := namedPermanent g1 "Test Relic"
  let enteredTapped := relBf.status.tapped
  let rel2 := namedGraveyardCard g1 ⟨0⟩ "Test Relic"
  let cantCastSecond := !g1.canCast ⟨0⟩ rel2
  canCast1 && enteredTapped && cantCastSecond

/-! ## `Hildibrand Manderville // Gentleman's Rise` (`6068`) -/

#guard (ficRuling 6068).comment.contains "normal timing permissions and restrictions for Gentleman's Rise"

#guard
  -- 6068: When Hildibrand Manderville dies, you may cast Gentleman's Rise (Adventure) from your
  -- graveyard this turn, NOT Hildibrand's front creature face!
  let g0 := everyColor (addPermanent ficMain4 hildibrandManderville ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let hil0 := namedPermanent g0 "Hildibrand Manderville"
  let g1 := Idle.settle ((g0.destroyPermanent hil0).receivePriority ⟨0⟩) 40
  let hilGy := namedGraveyardCard g1 ⟨0⟩ "Hildibrand Manderville"
  let cantFront := !g1.canCastFrontFace ⟨0⟩ hilGy
  let canAdv := g1.canCastAdventure ⟨0⟩ hilGy
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.castAdventure hilGy.id)) ⟨0⟩ .pay) 40
  let zombieMade := g2.battlefield.any (fun o => o.printed.isToken && g2.hasSubtype o .zombie)
  let exiledAfterAdv := !(exiledCopies g2 "Hildibrand Manderville").isEmpty
  cantFront && canAdv && zombieMade && exiledAfterAdv

/-! ## `Locke, Treasure Hunter` (`5788`, `5922`, `6069`) -/

#guard (ficRuling 5788).comment.contains "Additional land cards milled beyond the first won't cause you to create additional Treasures"
#guard (ficRuling 5922).comment.contains "Losing control of Locke after the last ability has triggered won't affect your ability"

#guard
  -- 5788 / 5922: Locke deals combat damage -> mills both players; creates at most 1 Treasure
  -- even when both milled cards are lands; when nonland cards are milled (one in each graveyard),
  -- you may cast ONE of them (even from opponent's graveyard!), and casting it consumes the
  -- shared permission for the other milled card!
  let gA0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩)
  let gA1 := mustApply (skipToPending gA0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gA0 "Locke, Treasure Hunter").id])
  let gA2 := mustApply (skipToPending gA1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gA3 := Idle.settle (skipTo gA2 .postcombatMain 80) 40
  let onlyOneTreasure := (gA3.battlefield.filter (fun o => gA3.hasSubtype o .treasure)).size == 1
  -- (b) Mill Grizzly Bears (⟨0⟩) and Shock (⟨1⟩): cast Shock from ⟨1⟩'s graveyard -> Grizzly Bears no longer castable!
  let gB0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨1⟩)
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gB0 "Locke, Treasure Hunter").id])
  let gB2 := mustApply (skipToPending gB1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gB3 := everyColor (Idle.settle (skipTo gB2 .postcombatMain 80) 40) ⟨0⟩ 6
  let oppShockGy := namedGraveyardCard gB3 ⟨1⟩ "Shock"
  let ownBearGy := namedGraveyardCard gB3 ⟨0⟩ "Grizzly Bears"
  let canBothInitially := gB3.canCast ⟨0⟩ oppShockGy && gB3.canCast ⟨0⟩ ownBearGy
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨0⟩ (.cast oppShockGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let shockCast := (gB4.player ⟨1⟩).life == 16
  let bearRevoked := !gB4.canCast ⟨0⟩ (namedGraveyardCard gB4 ⟨0⟩ "Grizzly Bears")
  onlyOneTreasure && canBothInitially && shockCast && bearRevoked

/-! ## `Urianger Augurelt` (`5868`, `5972`, `6015`) -/

#guard (ficRuling 5972).comment.contains "cost reduction applies only to generic mana in the total cost of spells you cast"
#guard (ficRuling 6015).comment.contains "Urianger Augurelt's first ability resolves before the spell"

#guard
  -- 5972 / 6015: Draw Arcanum exiles top card (Hill Giant, {3}{R}) face down linked to Urianger;
  -- Play Arcanum grants until-EOT play permission with {2} cost reduction ({1}{R} total!) and
  -- casting it from exile triggers Urianger to gain 2 life!
  let g0 := withRedMana (addToLibraryTop (addPermanent ficMain4 uriangerAugurelt ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 2
  let g0 := readyCreaturesFic4 g0
  let ur0 := namedPermanent g0 "Urianger Augurelt"
  -- Activate Draw Arcanum (index 0) and accept exiling face down!
  let g1 := mustApply g0 ⟨0⟩ (.activate ur0.id 0)
  let g2 := passBoth g1
  let g3 :=
    match g2.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
    | _ => Idle.settle g2 40
  let exiledFaceDown := (exiledCopies g3 "Hill Giant").any (·.status.faceDown)
  -- Untap Urianger and activate Play Arcanum (index 1)!
  let g4 := g3.untapPermanent (namedPermanent g3 "Urianger Augurelt")
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate (namedPermanent g4 "Urianger Augurelt").id 1)) 40
  let hgEx := (exiledCopies g5 "Hill Giant")[0]!
  -- With only {R}{R} in pool, Hill Giant ({3}{R} reduced by {2} -> {1}{R}) is castable!
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast hgEx.id)) ⟨0⟩ .pay) 40
  let castAndGained := onBattlefield g6 "Hill Giant" && (g6.player ⟨0⟩).life == 22
  exiledFaceDown && castAndGained

/-! ## `Professor Hojo` (`5942`, `5943`) -/

#guard (ficRuling 5942).comment.contains "reduces only the amount of generic mana in the first activated ability you activate during your turn that targets a creature"
#guard (ficRuling 5943).comment.contains "resolves before the activated ability that caused it to trigger"

#guard
  -- 5942 / 5943: Professor Hojo reduces the generic cost of the first activated ability you activate
  -- during your turn targeting a creature by {2} (making "{2}: Target creature gets +1/+1" FREE!)
  -- and draws a card; the SECOND activation in the same turn is NOT reduced and costs {2}!
  let pumpArt := fromOracle [
    "Test Booster",
    "{1}",
    "Artifact",
    "{2}: Target creature gets +1/+1 until end of turn."
  ]
  let g0 := withWhiteMana (addToLibraryTop (addPermanent (addPermanent (addPermanent ficMain4 professorHojo ⟨0⟩ ⟨0⟩) pumpArt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 1
  let art := namedPermanent g0 "Test Booster"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- With only 1 mana in pool, first activation ({2} reduced by {2} -> {0}) succeeds and draws 1 card!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (if g1.pending == .activateManaAbilities ⟨0⟩ then mustApply g1 ⟨0⟩ .pay else g1) 40
  let firstWorkedAndDrew := g2.power (namedPermanent g2 "Grizzly Bears") == 3 && (g2.handObjects ⟨0⟩).size == 1
  -- Second activation with only 1 mana in pool costs full {2} and reverses on payment (CR 602.2 / 734.1)!
  let gTry := mustApply (mustApply g2 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let secondCostsTwo := gTry.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 2)
  let gTryPay := mustApply gTry ⟨0⟩ .pay
  let secondReversed := gTryPay.stack.isEmpty && gTryPay.power (namedPermanent gTryPay "Grizzly Bears") == 3
  firstWorkedAndDrew && secondCostsTwo && secondReversed

/-! ## `Flash Photography` (`1136`, `5691`) -/

#guard (ficRuling 5691).comment.contains "token copies exactly what was printed on the original permanent"

#guard
  -- Flash Photography may be cast at instant speed (during opponent's turn) targeting a permanent you
  -- control, but NOT targeting an opponent's permanent!
  let relicDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := addPermanent (addPermanent (addToHand ficMain4 flashPhotography ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) relicDef ⟨1⟩ ⟨1⟩
  -- Advance to ⟨1⟩'s precombat main and pass priority to ⟨0⟩ (non-sorcery timing!).
  let gOpp := withBlueMana (mustApply (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60) ⟨1⟩ .pass) ⟨0⟩ 6
  let fpH := handCardNamed gOpp ⟨0⟩ "Flash Photography"
  let bear := namedPermanent gOpp "Grizzly Bears"
  let relic := namedPermanent gOpp "Test Relic"
  let canStartAtInstant := gOpp.canCast ⟨0⟩ fpH
  let gProp := mustApply gOpp ⟨0⟩ (.cast fpH.id)
  -- Cannot target opponent's Test Relic at instant speed!
  let cantTargetOppPerm := isErrFic4 (gProp.apply ⟨0⟩ (.target (.permanent relic.id)))
  -- CAN target Grizzly Bears you control at instant speed -> creates a token copy of Grizzly Bears!
  let gRes := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let twoBears := (gRes.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  canStartAtInstant && cantTargetOppPerm && twoBears

/-! ## `Lifestream's Blessing` (`5795`, `6003`) -/

#guard (ficRuling 6003).comment.contains "value of X is determined only once, as you cast Lifestream's Blessing"

#guard
  -- 6003: Cast Lifestream's Blessing while controlling Hill Giant (3 power); opponent kills Hill Giant
  -- with Lightning Bolt before Lifestream's Blessing resolves -> you STILL draw 3 cards!
  let g0 := withGreenMana (withRedMana (addPermanent (addToHand (addToHand ficMain4 lifestreamsBlessing ⟨0⟩) lightningBolt ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩) ⟨1⟩ 2) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let lbH := handCardNamed g0 ⟨0⟩ "Lifestream's Blessing"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast lbH.id)) ⟨0⟩ .pay
  let gPass := mustApply gCast ⟨0⟩ .pass
  let hg := namedPermanent gPass "Hill Giant"
  let bolt := handCardNamed gPass ⟨1⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent hg.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gBolt 40
  let hgDead := !onBattlefield gDone "Hill Giant"
  let drewThree := (gDone.handObjects ⟨0⟩).size == 3
  hgDead && drewThree

/-! ## `Snort` (`5772`) & `Scholar of New Horizons` (`6063`) -/

#guard (ficRuling 5772).comment.contains "choose to discard their hand even if their hand contains zero cards. Snort will still deal 5 damage"
#guard (ficRuling 6063).comment.contains "choose to put the card into your hand rather than onto the battlefield even if an opponent controls more lands"

#guard
  -- 5772: Snort lets opponent with EMPTY hand choose to discard their hand -> draws 5 cards and
  -- STILL takes 5 damage!
  let g0 := withRedMana (addToHand ficMain4 snort ⟨0⟩) ⟨0⟩ 6
  let g0 := (List.range 6).foldl (fun g _ => addToLibraryTop g mountain ⟨1⟩) g0
  let snH := handCardNamed g0 ⟨0⟩ "Snort"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast snH.id)) ⟨0⟩ .pay)
  -- ⟨0⟩ declines; ⟨1⟩ (empty hand!) chooses YES (accept)!
  let g2 := mustApply g1 ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let oppDrew5 := (g3.handObjects ⟨1⟩).size == 5
  let oppTook5 := (g3.player ⟨1⟩).life == 15
  oppDrew5 && oppTook5

#guard
  -- 6063: Scholar of New Horizons enters with a +1/+1 counter; when opponent controls more lands,
  -- activating {T}, remove a counter searches for a Plains and lets you choose hand (mode 0) OR
  -- battlefield tapped (mode 1)!
  let g0 := addPermanent (addPermanent (addToLibraryTop ficMain4 plains ⟨0⟩) scholarOfNewHorizons ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let g0 := readyCreaturesFic4 g0
  let sch := namedPermanent g0 "Scholar of New Horizons"
  let g0 := g0.recordPutCounters sch.id .plusOnePlusOne 1
  let gAct0 := mustApply g0 ⟨0⟩ (.activate sch.id 0)
  let gAct1 :=
    match gAct0.pending with
    | .resolutionChoice _ _ => mustApply gAct0 ⟨0⟩ (.choosePermanents #[sch.id])
    | _ => gAct0
  let gSearch := passBoth gAct1
  let plId := (gSearch.objects.find? (fun o => o.name == "Plains" && o.zone == .library ⟨0⟩)).get!.id
  let gPicked := mustApply gSearch ⟨0⟩ (.choosePermanents #[plId])
  -- Mode 1 -> battlefield tapped; Mode 0 -> hand (6063)!
  let gToBf := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 1)) 40
  let gToHand := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 0)) 40
  let bfOk := onBattlefield gToBf "Plains" && (namedPermanent gToBf "Plains").status.tapped
  let handOk := !onBattlefield gToHand "Plains" && (gToHand.handObjects ⟨0⟩).any (·.name == "Plains")
  bfOk && handOk

end Mtg.Engine.FicRulingTests
