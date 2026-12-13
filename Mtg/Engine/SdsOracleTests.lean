import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from SdsOracleTests.lean
/-!
# Star Trek Stardates (SDS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Stardates* (SDS) is recorded in `uniqueOracleRulings`. Full SDS
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SDS rulings live in `Mtg.Engine.SdsOracleTests2`,
`Mtg.Engine.SdsOracleTests3`, and `Mtg.Engine.Tests.StarTrekStardates`.
-/

namespace Mtg.Engine.SdsRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueSdsOracleRulingCount == 99
#guard uniqueSdsOracleRulings.all (fun r => (sdsRuling r.id).id == r.id)
#guard uniqueSdsOracleRulings.all (fun r => r.sets.any (· == "sds"))

end Mtg.Engine.SdsRulingTests.Part1

-- Merged from SdsOracleTests2.lean
/-
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 1)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Arcum Dagsson` through `Loot, Exuberant Explorer`), tagged with their ids in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sdsMain : Game :=
  skipTo started .precombatMain 40

private def sdsNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1695–1697 — Arcum Dagsson
-/

#guard (sdsRuling 1695).comment.contains "targets an artifact creature, not the player who controls it"
#guard (sdsRuling 1696).comment.contains "If the target is legal but not sacrificed"
#guard (sdsRuling 1697).comment.contains "will be put onto the stack at the same time"

/- Ruling 1695 & 1696: Arcum Dagsson targets an artifact creature (even when its
controller has hexproof); if the target is legal when resolving, its controller
sacrifices it and may search their library for a noncreature artifact card. If
the target becomes illegal before resolution, no player searches. If the target
is legal but cannot be sacrificed (e.g. a static preventing sacrificing), its
controller still searches. -/
#guard
  let artCreature := fromOracle ["Test Automaton", "{2}", "Artifact Creature — Construct", "2/2"]
  let noncreatureArt := fromOracle ["Test Relic", "{1}", "Artifact"]
  let cantSacAura := fromOracle ["No-Sac Seal", "{1}{W}", "Enchantment", "You can't sacrifice permanents."]
  let oppHexproof := fromOracle ["Hexproof Ward", "{W}", "Enchantment", "You have hexproof."]
  let g0 := addPermanent sdsMain arcumDagsson ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 oppHexproof ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 artCreature ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 noncreatureArt ⟨1⟩
  let arcum := namedPermanent g0 "Arcum Dagsson"
  let auto := namedPermanent g0 "Test Automaton"
  -- Ruling 1695: targets opponent's artifact creature even though opponent has hexproof.
  let g1 := mustApply g0 ⟨0⟩ (.activate arcum.id 0)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent auto.id))
  -- Normal resolution: opponent sacrifices Test Automaton and searches their library for Test Relic.
  let gNorm := passBoth g1
  let gNorm := mustApply gNorm ⟨1⟩ .accept
  let relic := (gNorm.objects.find? (fun o => o.name == "Test Relic")).get!
  let gNorm := mustApply gNorm ⟨1⟩ (.choosePermanents #[relic.id])
  let normOk := !onBattlefield gNorm "Test Automaton" && onBattlefield gNorm "Test Relic" &&
    (gNorm.controllerOf (namedPermanent gNorm "Test Relic") == some ⟨1⟩)
  -- Ruling 1696 (part 1): if target becomes illegal (leaves battlefield), no search happens.
  let gIll := g1.moveToOwnerGraveyard (namedPermanent g1 "Test Automaton") "removed"
  let gIll := passBoth gIll
  let illOk := gIll.pending == .none && !onBattlefield gIll "Test Relic"
  -- Ruling 1696 (part 2): if target is legal but cannot be sacrificed, controller still searches.
  let gCant := addPermanent g1 cantSacAura ⟨1⟩ ⟨1⟩
  let gCant := passBoth gCant
  let gCant := mustApply gCant ⟨1⟩ .accept
  let relic2 := (gCant.objects.find? (fun o => o.name == "Test Relic")).get!
  let gCant := mustApply gCant ⟨1⟩ (.choosePermanents #[relic2.id])
  let cantOk := onBattlefield gCant "Test Automaton" && onBattlefield gCant "Test Relic"
  normOk && illOk && cantOk

/- Ruling 1697: triggered abilities from the sacrifice and from the noncreature
artifact entering wait and go on the stack at the same time once Arcum's ability
finishes resolving. -/
#guard
  let artCreature := fromOracle ["Sac Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let noncreatureArt := fromOracle ["Enter Relic", "{1}", "Artifact"]
  let watcher := fromOracle [
    "Dual Watcher", "{2}", "Artifact",
    "Whenever you sacrifice a permanent, you gain 1 life.",
    "Whenever another artifact enters, you gain 2 life."
  ]
  let g := addPermanent sdsMain arcumDagsson ⟨0⟩ ⟨0⟩
  let g := addPermanent g artCreature ⟨0⟩ ⟨0⟩
  let g := addPermanent g watcher ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g noncreatureArt ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Arcum Dagsson").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Sac Bot").id))
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .accept
  let relic := (g.objects.find? (fun o => o.name == "Enter Relic")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  -- Both triggers fire together, so player 0 gets a CR 603.3b trigger-order choice!
  let bothQueued := g.pending == .chooseTriggerToStack ⟨0⟩ && g.waitingTriggers.size == 2
  let g := Idle.settle g 20
  bothQueued && (g.player ⟨0⟩).life == 23

/-!
## 19, 20, 1555, 1698 — Bristly Bill, Spine Sower
-/

#guard (sdsRuling 19).comment.contains "doesn't trigger if a permanent already on the battlefield becomes a land"
#guard (sdsRuling 20).comment.contains "triggers whenever a land you control enters for any reason"
#guard (sdsRuling 1555).comment.contains "put them on the stack in any order"
#guard (sdsRuling 1698).comment.contains "put a number of +1/+1 counters on it equal to the number it already has"

/- Ruling 20 & 1698: Bristly Bill's landfall triggers when a land enters, and
its activated ability doubles +1/+1 counters by putting that many +1/+1 counters
on each creature (interacting with counter-putting modifiers). -/
#guard
  let counterPlus := fromOracle [
    "Counter Booster", "{2}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]
  let g := addPermanent sdsMain bristlyBillSpineSower ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  let g := passBoth g
  let afterLandfall := (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1
  -- Add counter-doubler/plus-1 replacement and activate Bristly Bill's {3}{G}{G} doubling ability:
  -- Bears has 1 counter -> doubling tries to put 1 -> boosted to +2 -> total 3 counters!
  let g := addPermanent g counterPlus ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 5
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Bristly Bill, Spine Sower").id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  afterLandfall && (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 3

/-!
## 1699–1701 — Bruvac the Grandiloquent
-/

#guard (sdsRuling 1699).comment.contains "without using the word \"mill,\" Bruvac's ability doesn't apply"
#guard (sdsRuling 1700).comment.contains "errata to instruct a player to mill cards"
#guard (sdsRuling 1701).comment.contains "each opponent mills four times as many cards"

/- Rulings 1699 & 1701: one Bruvac doubles opponent's mill (2 -> 4); two Bruvacs
quadruple it (2 -> 8); three octuple it (1 -> 8); controller's own mill is
unaffected; non-mill graveyard moves (like discarding) are unaffected. -/
#guard
  let g1 := addPermanent sdsMain bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let oppLibBefore := (g1.player ⟨1⟩).library.size
  let myLibBefore := (g1.player ⟨0⟩).library.size
  let g1Opp := g1.mill ⟨1⟩ 2
  let g1Me := g1.mill ⟨0⟩ 2
  let oneOk := (g1Opp.player ⟨1⟩).library.size == oppLibBefore - 4 &&
    (g1Me.player ⟨0⟩).library.size == myLibBefore - 2
  -- Two Bruvacs (legend rule off): 2 * 4 = 8 cards milled.
  let g2 := g1.createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let g2 := addPermanent g2 bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g2Opp := g2.mill ⟨1⟩ 2
  let twoOk := (g2Opp.player ⟨1⟩).library.size == oppLibBefore - 8
  -- Three Bruvacs: 1 * 8 = 8 cards milled.
  let g3 := addPermanent g2 bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g3Opp := g3.mill ⟨1⟩ 1
  let threeOk := (g3Opp.player ⟨1⟩).library.size == oppLibBefore - 8
  -- Non-mill move (discard) is untouched by Bruvac (Ruling 1699).
  let gyBefore := (g1.player ⟨1⟩).graveyard.size
  let gDisc := (g1.move ((g1.player ⟨1⟩).hand[0]!) (.graveyard ⟨1⟩) none (verb := some .discard)).1
  let discOk := (gDisc.player ⟨1⟩).graveyard.size == gyBefore + 1
  oneOk && twoOk && threeOk && discOk

/- CR 616.1 + CR 701.17c: `millThenPutFromGy` and `millThenChooseForHand` must
defer slicing the library until non-commuting mill replacements (Bruvac's ×2
plus an additive +1 mill replacement) are ordered by the affected player, so
cards milled only because of the chosen order (including cards redirected to a
public zone such as exile) are still eligible to move to hand. -/
#guard
  let land5 : CardDef := { island with name := "SDS Mill Land 5" }
  let land6 : CardDef := { island with name := "SDS Mill Land 6" }
  let g0 := addPermanent sdsMain bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g0 :=
    [land6, land5, grizzlyBears, grizzlyBears, grizzlyBears, grizzlyBears].foldl
      (fun g c => addToLibraryTop g c ⟨1⟩) g0
  let addMillId : ReplacementId := { kind := .addMill, object := none }
  let bruvacId : ReplacementId :=
    { kind := .multiplyMill, object := some (namedPermanent g0 "Bruvac the Grandiloquent").id }
  let g0 := g0.createEffect
    (.replacement { id := addMillId, affectedPlayer := ⟨1⟩, kind := .modifyMill ⟨1⟩ 1 1 })
  -- 1. `millThenPutFromGy` with `types := #[.land]` and `types := #[]` under both CR 616.1 orders.
  let gPutTyped := g0.millThenPutFromGy ⟨1⟩ 2 (fun o => o.printed.isLand) (types := #[.land])
  let putTypedPaused :=
    match gPutTyped.pending with
    | .chooseReplacement p cs => p == ⟨1⟩ && cs.size == 2
    | _ => false
  -- Additive first: (2 + 1) * 2 = 6 -> both Land 5 and Land 6 move to hand.
  let gPutAdd := mustApply gPutTyped ⟨1⟩ (.chooseReplacement addMillId)
  let putAddOk :=
    gPutAdd.pending == .none &&
    (gPutAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gPutAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    Game.replayEvents gPutAdd.events == gPutAdd
  -- Bruvac first: 2 * 2 + 1 = 5 -> Land 5 moves to hand, Land 6 stays in library.
  let gPutMult := mustApply gPutTyped ⟨1⟩ (.chooseReplacement bruvacId)
  let putMultOk :=
    gPutMult.pending == .none &&
    (gPutMult.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    !(gPutMult.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    (gPutMult.player ⟨1⟩).library.any (fun id => (gPutMult.object! id).name == "SDS Mill Land 6") &&
    Game.replayEvents gPutMult.events == gPutMult
  -- Same check with `types := #[]` (custom predicate matched via `matchedPreIds`).
  let gPutUntyped := g0.millThenPutFromGy ⟨1⟩ 2 (fun o => o.printed.isLand)
  let gPutUntypedAdd := mustApply gPutUntyped ⟨1⟩ (.chooseReplacement addMillId)
  let putUntypedOk :=
    gPutUntypedAdd.pending == .none &&
    (gPutUntypedAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gPutUntypedAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6")
  -- 2. `millThenChooseForHand` (`types := #[]`) combined with graveyard-to-exile redirect (CR 701.17c).
  let exileId : ReplacementId := { kind := .exileOppDeath, object := none }
  let gEx := g0.createEffect
    (.replacement { id := exileId, affectedPlayer := ⟨1⟩, kind := .exileInsteadOfGraveyard none false })
  let gChoose := gEx.millThenChooseForHand ⟨1⟩ 2 (fun o => o.printed.isLand) 2 false
  let choosePaused :=
    match gChoose.pending with
    | .chooseReplacement p cs => p == ⟨1⟩ && cs.size == 2
    | _ => false
  -- Additive first (6 milled to exile): both Land 5 and Land 6 offered and moved to hand.
  let gChooseAddPrompt := mustApply gChoose ⟨1⟩ (.chooseReplacement addMillId)
  let offeredAdd :=
    match gChooseAddPrompt.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, .. }) =>
      if p == ⟨1⟩ then ids else #[]
    | _ => #[]
  let gChooseAddDone :=
    match gChooseAddPrompt.answerResolutionChoice ⟨1⟩ (.objects offeredAdd) with
    | .ok g' => g'
    | .error _ => gChooseAddPrompt
  let chooseAddOk :=
    offeredAdd.size == 2 &&
    gChooseAddDone.pending == .none &&
    (gChooseAddDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gChooseAddDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    Game.replayEvents gChooseAddDone.events == gChooseAddDone
  -- Bruvac first (5 milled to exile): only Land 5 offered; Land 6 stays in library.
  let gChooseMultPrompt := mustApply gChoose ⟨1⟩ (.chooseReplacement bruvacId)
  let offeredMult :=
    match gChooseMultPrompt.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, .. }) =>
      if p == ⟨1⟩ then ids else #[]
    | _ => #[]
  let gChooseMultDone :=
    match gChooseMultPrompt.answerResolutionChoice ⟨1⟩ (.objects offeredMult) with
    | .ok g' => g'
    | .error _ => gChooseMultPrompt
  let chooseMultOk :=
    offeredMult.size == 1 &&
    gChooseMultDone.pending == .none &&
    (gChooseMultDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    !(gChooseMultDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    (gChooseMultDone.player ⟨1⟩).library.any (fun id => (gChooseMultDone.object! id).name == "SDS Mill Land 6") &&
    Game.replayEvents gChooseMultDone.events == gChooseMultDone
  putTypedPaused && putAddOk && putMultOk && putUntypedOk &&
    choosePaused && chooseAddOk && chooseMultOk

/-!
## 94 — Captain Sisay
-/

#guard (sdsRuling 94).comment.contains "you don't have to find the card if you don't want to"

/- Ruling 94: Captain Sisay searches for a legendary card, and the player may
decline to find one even when a legendary card is in their library. -/
#guard
  let g := addPermanent sdsMain captainSisay ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g kenrithTheReturnedKing ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Captain Sisay").id 0)
  let g := passBoth g
  -- Finding the legendary card puts it into hand.
  let ken := (g.objects.find? (fun o => o.name == "Kenrith, the Returned King")).get!
  let gFound := mustApply g ⟨0⟩ (.choosePermanents #[ken.id])
  let foundOk := (gFound.handObjects ⟨0⟩).any (·.name == "Kenrith, the Returned King")
  -- Declining finds nothing even though Kenrith is in the library.
  let gDecl := mustApply g ⟨0⟩ .decline
  let declOk := !(gDecl.handObjects ⟨0⟩).any (·.name == "Kenrith, the Returned King") &&
    gDecl.pending == .none
  foundOk && declOk

/-!
## 1702–1703 — Decree of Pain
-/

#guard (sdsRuling 1702).comment.contains "triggered ability will resolve before you draw a card from the cycling ability"
#guard (sdsRuling 1703).comment.contains "cycling ability and the triggered ability are separate"

-- Rulings 1702 & 1703: cycling Decree of Pain puts cycling on the stack first
-- and its -2/-2 trigger on top of it, so creatures shrink before the draw resolves;
-- countering the trigger still lets the cycling ability draw a card.
#guard
  let g := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToHand g decreeOfPain ⟨0⟩
  let g := withBlackMana g ⟨0⟩ 5
  let handBefore := (g.player ⟨0⟩).hand.size - 1 -- after discarding Decree
  let g := mustApply g ⟨0⟩ (.activate (handCardNamed g ⟨0⟩ "Decree of Pain").id 0)
  let g := mustApply g ⟨0⟩ .pay
  -- Stack has cycling ability below (idx 0) and triggered ability on top (idx 1).
  let stackOk := g.stack.size == 2 &&
    (g.object! g.stack[1]!.objectId).triggeredAbility.isSome &&
    (g.object! g.stack[0]!.objectId).abilityEffect.isSome
  -- Resolving top of stack shrinks and kills Grizzly Bears BEFORE drawing.
  let gAfterTrig := passBoth g
  let trigBeforeDrawOk := !onBattlefield gAfterTrig "Grizzly Bears" &&
    (gAfterTrig.player ⟨0⟩).hand.size == handBefore &&
    gAfterTrig.stack.size == 1
  -- Resolving the cycling ability draws a card.
  let gAfterCycle := passBoth gAfterTrig
  let drawOk := (gAfterCycle.player ⟨0⟩).hand.size == handBefore + 1
  -- Ruling 1703: countering the triggered ability leaves cycling on stack to still draw.
  let gCountered := g.counterStackSpell g.stack[1]!.objectId
  let gCounteredDone := passBoth gCountered
  let separateOk := onBattlefield gCounteredDone "Grizzly Bears" &&
    (gCounteredDone.player ⟨0⟩).hand.size == handBefore + 1
  stackOk && trigBeforeDrawOk && drawOk && separateOk

/-!
## 1704–1713 — Drivnod, Carnage Dominus
-/

#guard (sdsRuling 1704).comment.contains "creature's own \"when this creature dies\" triggered abilities"
#guard (sdsRuling 1705).comment.contains "causes the ability to trigger twice"
#guard (sdsRuling 1706).comment.contains "artifact is put into a graveyard from the battlefield"
#guard (sdsRuling 1707).comment.contains "leaves the battlefield\" will trigger twice if that creature leaves the battlefield by dying"
#guard (sdsRuling 1708).comment.contains "whenever you sacrifice a creature\" triggers only once"
#guard (sdsRuling 1709).comment.contains "land that has become a creature dies"
#guard (sdsRuling 1710).comment.contains "at the same time that another permanent you control leaves the battlefield"
#guard (sdsRuling 1711).comment.contains "at the same time as Drivnod (including Drivnod itself dying)"
#guard (sdsRuling 1712).comment.contains "trigger three times, not four"
#guard (sdsRuling 1713).comment.contains "from anywhere\" to trigger twice only if Drivnod and that permanent are both still on the battlefield"

/- Rulings 1704, 1706, 1707, 1708: Drivnod doubles own dies triggers, artifact-to-GY
triggers on an artifact creature, and LTB triggers when dying, but does NOT double
"whenever you sacrifice a creature" triggers. -/
#guard
  let selfDie := fromOracle ["Dying Imp", "{B}", "Creature — Imp", "1/1", "When this creature dies, you gain 1 life."]
  let artBot := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "1/1"]
  let artWatch := fromOracle ["Art Watch", "{2}", "Artifact", "Whenever an artifact is put into a graveyard from the battlefield, you gain 1 life."]
  let ltbWatch := fromOracle ["LTB Watch", "{2}", "Enchantment", "Whenever a creature leaves the battlefield, you gain 1 life."]
  let sacWatch := fromOracle ["Sac Watch", "{2}", "Enchantment", "Whenever you sacrifice a creature, you gain 1 life."]
  -- 1704: own dies trigger fires twice (+2 life).
  let g1 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) selfDie ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Dying Imp")) 20
  let r1704 := (g1.player ⟨0⟩).life == 22
  -- 1706 & 1707: artifact creature dying triggers artWatch twice (+2) and ltbWatch twice (+2).
  let g2 := addPermanent (addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    artBot ⟨0⟩ ⟨0⟩) artWatch ⟨0⟩ ⟨0⟩) ltbWatch ⟨0⟩ ⟨0⟩
  let g2 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Test Bot")) 20
  let r1706_1707 := (g2.player ⟨0⟩).life == 24
  -- 1708: sacrificing a creature triggers sacWatch only ONCE (+1), not twice.
  let g3 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) sacWatch ⟨0⟩ ⟨0⟩
  let g3 := Idle.settle (g3.sacrificeToGraveyard (namedPermanent g3 "Grizzly Bears") "sac") 20
  let r1708 := (g3.player ⟨0⟩).life == 21
  r1704 && r1706_1707 && r1708

/- Rulings 1711 & 1712: Drivnod dying triggers a dies-watcher twice; controlling
two Drivnods (including when the second enters and dies to the legend rule!)
causes dies triggers to fire THREE times, not four. -/
#guard
  let dieWatch := fromOracle ["Death Watcher", "{1}{B}", "Enchantment", "Whenever a creature dies, you gain 1 life."]
  -- 1711: Drivnod itself dying still doubles Death Watcher (+2 life).
  let g1 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) dieWatch ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Drivnod, Carnage Dominus")) 20
  let r1711 := (g1.player ⟨0⟩).life == 22
  -- 1712: Two Drivnods + legend rule -> 3 triggers (+3 life)!
  let g2 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) dieWatch ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 drivnodCarnageDominus ⟨0⟩
  let g2 := withBlackMana g2 ⟨0⟩ 5
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Drivnod, Carnage Dominus").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  -- Legend rule prompts to keep one; keep the first one, the other dies with 2 Drivnods on board.
  let keepId := (g2.battlefield.find? (·.name == "Drivnod, Carnage Dominus")).get!.id
  let g2 := mustApply g2 ⟨0⟩ (.keepLegend keepId)
  let g2 := Idle.settle g2 20
  let r1712 := (g2.player ⟨0⟩).life == 23
  r1711 && r1712

/- Ruling 1713: "from anywhere" trigger fires twice when Drivnod stays on the
battlefield, but only ONCE (or zero if watcher also died) if Drivnod dies at the
same time as the creature. -/
#guard
  let fromAnywhere := fromOracle [
    "Anywhere Watcher", "{2}{B}", "Enchantment",
    "Whenever a creature card is put into a graveyard from anywhere, you gain 1 life."
  ]
  -- Drivnod survives: nontoken creature dying triggers Anywhere Watcher twice (+2).
  let g1 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    fromAnywhere ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Grizzly Bears")) 20
  let survivesOk := (g1.player ⟨0⟩).life == 22
  -- Drivnod dies simultaneously with Grizzly Bears (Decree of Pain):
  -- Drivnod is NOT on the battlefield immediately after the batch, so Anywhere Watcher
  -- triggers ONCE per dying creature (2 creatures = +2 life, NOT +4 life!).
  let g2 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    fromAnywhere ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 decreeOfPain ⟨0⟩
  let g2 := withBlackMana g2 ⟨0⟩ 8
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Decree of Pain").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := Idle.settle g2 30
  let simultaneousOk := (g2.player ⟨0⟩).life == 22
  survivesOk && simultaneousOk

/-!
## 1446–1448, 1714 — Ertai Resurrected
-/

#guard (sdsRuling 1446).comment.contains "Activated abilities are written in the form"
#guard (sdsRuling 1447).comment.contains "Triggered abilities use the word"
#guard (sdsRuling 1448).comment.contains "delayed triggered ability"
#guard (sdsRuling 1714).comment.contains "replacement effects, such as a permanent entering the battlefield tapped"

/- Ertai Resurrected: flash + choose up to one ETB (0 modes, mode 1 counters a
spell/ability and draws its controller a card, mode 2 destroys another creature
and draws its controller a card). -/
#guard
  let g0 := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 ertaiResurrected ⟨0⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 3) ⟨0⟩ 1
  -- Mode 2: destroy Grizzly Bears, opponent draws 1 card.
  let oppHandBefore := (g0.player ⟨1⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Ertai Resurrected").id)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := passBoth g1
  let g1 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent (namedPermanent g1 "Grizzly Bears").id))
  let g1 := passBoth g1
  let mode2Ok := !onBattlefield g1 "Grizzly Bears" &&
    (g1.player ⟨1⟩).hand.size == oppHandBefore + 1
  -- Up to one: declining to choose a mode resolves cleanly with 0 modes!
  let g2 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Ertai Resurrected").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  let g2 := mustApply g2 ⟨0⟩ .decline
  let g2 := passBoth g2
  let zeroModeOk := onBattlefield g2 "Ertai Resurrected" && onBattlefield g2 "Grizzly Bears" &&
    (g2.player ⟨1⟩).hand.size == oppHandBefore
  mode2Ok && zeroModeOk

/-!
## 1715–1723 — Flare of Fortitude
-/

#guard (sdsRuling 1715).comment.contains "life-gain or life-loss part simply has no effect"
#guard (sdsRuling 1716).comment.contains "payment of any amount of life other than 0 life"
#guard (sdsRuling 1717).comment.contains "doesn't prevent damage. Rather, it changes the results"
#guard (sdsRuling 1718).comment.contains "trigger whenever damage is dealt to you will still trigger"
#guard (sdsRuling 1719).comment.contains "replace having you gain life with some other event won't be able to be applied"
#guard (sdsRuling 1720).comment.contains "replace an event with having you gain life"
#guard (sdsRuling 1721).comment.contains "set your life total to a certain number"
#guard (sdsRuling 1722).comment.contains "exchange life totals with another player"
#guard (sdsRuling 1723).comment.contains "damage dealt to you by commanders will still be counted"

/- Rulings 1715–1721: casting Flare of Fortitude via its alternative cost
(sacrificing a nontoken white creature) locks your life total (gain/lose/set all
do nothing, paying >0 life is illegal while paying 0 is allowed, lifelink damage
to you still gains the attacker's controller life while your life stays 20, and
damage-dealt triggers still trigger) and grants permanents you control hexproof
and indestructible until end of turn. -/
#guard
  let whiteGuy := fromOracle ["White Squire", "{W}", "Creature — Human", "1/1"]
  let lifelinkOpp := fromOracle ["Vampire Raider", "{2}{B}", "Creature — Vampire", "2/2", "Lifelink"]
  let dmgTrig := fromOracle ["Pain Alarm", "{1}", "Artifact", "Whenever a source deals damage to you, draw a card."]
  let g := addPermanent sdsMain whiteGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g dmgTrig ⟨0⟩ ⟨0⟩
  let g := addPermanent g lifelinkOpp ⟨1⟩ ⟨1⟩
  let g := addToHand g flareOfFortitude ⟨0⟩
  -- Cast Flare of Fortitude with 0 mana by sacrificing White Squire!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Flare of Fortitude").id)
  let g := mustApply g ⟨0⟩ (.announceAlternativeCast true)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "White Squire").id])
  let g := passBoth g
  let permsProtected := !onBattlefield g "White Squire" &&
    g.hasHexproof (namedPermanent g "Grizzly Bears") &&
    g.hasIndestructible (namedPermanent g "Grizzly Bears")
  -- 1715 & 1721: gainLife, loseLife, setLife do not change player 0's life total.
  let gNoChg := (g.gainLife ⟨0⟩ 5).loseLife ⟨0⟩ 3 |>.setLife ⟨0⟩ 10 "set 10"
  let lockedOk := (gNoChg.player ⟨0⟩).life == 20
  -- 1716: cannot pay >0 life, CAN pay 0 life.
  let payCostOk := !g.canPayLife ⟨0⟩ 2 && g.canPayLife ⟨0⟩ 0
  -- 1717 & 1718: Vampire Raider (lifelink) deals 2 damage to player 0 -> player 0 stays at 20,
  -- opponent STILL gains 2 life (22), and Pain Alarm STILL triggers (draws a card)!
  let handBefore := (g.player ⟨0⟩).hand.size
  let vamp := namedPermanent g "Vampire Raider"
  let gDmg := Idle.settle (g.dealDamageToPlayer ⟨0⟩ 2 (source := some vamp)) 20
  let dmgOk := (gDmg.player ⟨0⟩).life == 20 && (gDmg.player ⟨1⟩).life == 22 &&
    (gDmg.player ⟨0⟩).hand.size == handBefore + 1
  permsProtected && lockedOk && payCostOk && dmgOk

/-!
## 1724–1725 — Isshin, Two Heavens as One
-/

#guard (sdsRuling 1724).comment.contains "directly related to attacking"
#guard (sdsRuling 1725).comment.contains "causes the ability to trigger twice"

/- Rulings 1724 & 1725: Isshin doubles attack triggers (e.g. "whenever this
creature attacks, you gain 1 life" -> +2 life) but does NOT double "whenever
this creature becomes tapped" triggers (+1 life). -/
#guard
  let atkGuy := fromOracle ["Attack Healer", "{1}{W}", "Creature — Human", "2/2", "Whenever this creature attacks, you gain 1 life."]
  let tapGuy := fromOracle ["Tap Healer", "{1}{W}", "Creature — Human", "2/2", "Whenever this creature becomes tapped, you gain 1 life."]
  let g := addPermanent sdsMain isshinTwoHeavensAsOne ⟨0⟩ ⟨0⟩
  let g := addPermanent g atkGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g tapGuy ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Attack Healer").id, (namedPermanent g "Tap Healer").id])
  let g := Idle.settle g 20
  -- Attack Healer triggers TWICE (+2), Tap Healer triggers ONCE (+1) -> total 23 life!
  (g.player ⟨0⟩).life == 23

/-!
## 995, 1726 — Jhoira, Weatherlight Captain
-/

#guard (sdsRuling 995).comment.contains "resolves before the spell that caused it to trigger"
#guard (sdsRuling 1726).comment.contains "legendary supertype, the artifact card type, or the Saga enchantment subtype"

/- Rulings 995 & 1726: casting a legendary artifact (two historic qualities) still
triggers Jhoira only ONCE, and Jhoira's draw trigger resolves before the spell
(and even if the spell is countered). Casting a non-historic creature does not
trigger Jhoira. -/
#guard
  let legArt := fromOracle ["Test Mox", "{0}", "Legendary Artifact"]
  let g := addPermanent sdsMain jhoiraWeatherlightCaptain ⟨0⟩ ⟨0⟩
  let g := addToHand g legArt ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  -- Cast Legendary Artifact -> exactly 1 trigger on top of stack!
  let handAfterCast := (g.player ⟨0⟩).hand.size - 1
  let g1 := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test Mox").id)
  let oneTriggerOnTop := g1.stack.size == 2 &&
    (g1.object! g1.stack[1]!.objectId).triggeredAbility.isSome
  -- Counter Test Mox; Jhoira's trigger still resolves and draws 1 card!
  let g1c := g1.counterStackSpell g1.stack[0]!.objectId
  let g1c := passBoth g1c
  let counterStillDraws := (g1c.player ⟨0⟩).hand.size == handAfterCast + 1
  -- Non-historic Grizzly Bears does not trigger Jhoira.
  let g2 := withGreenMana g ⟨0⟩ 2
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Grizzly Bears").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let nonHistNoTrig := g2.stack.size == 1
  oneTriggerOnTop && counterStillDraws && nonHistNoTrig

/-!
## 1727–1728 — Kenrith, the Returned King
-/

#guard (sdsRuling 1727).comment.contains "affects only creatures on the battlefield at the time it resolves"
#guard (sdsRuling 1728).comment.contains "target a creature card in any player's graveyard. Its owner will control"

/- Rulings 1727 & 1728: Kenrith's {R} ability grants trample & haste only to
creatures already on the battlefield (not creatures entering later in the turn),
and Kenrith's {4}{B} ability can return an opponent's graveyard creature under
its owner's control (plus {1}{G} +1/+1 counter, {2}{W} gain 5, {3}{U} draw 1). -/
#guard
  let g := addPermanent sdsMain kenrithTheReturnedKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g hillGiant ⟨1⟩
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Kenrith, the Returned King").id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Existing Grizzly Bears has trample + haste; newly added Gray Ogre does not (Ruling 1727).
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let r1727 := g.hasTrample (namedPermanent g "Grizzly Bears") &&
    g.hasHaste (namedPermanent g "Grizzly Bears") &&
    !g.hasTrample (namedPermanent g "Gray Ogre") &&
    !g.hasHaste (namedPermanent g "Gray Ogre")
  -- Ruling 1728: {4}{B} returns Hill Giant from opponent's graveyard under opponent's control!
  let g := withBlackMana g ⟨0⟩ 5
  let hg := namedGraveyardCard g ⟨1⟩ "Hill Giant"
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Kenrith, the Returned King").id 4)
  let g := mustApply g ⟨0⟩ (.target (.card hg.id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let r1728 := onBattlefield g "Hill Giant" &&
    g.controllerOf (namedPermanent g "Hill Giant") == some ⟨1⟩
  r1727 && r1728

/-!
## 1729–1730 — Loot, Exuberant Explorer
-/

#guard (sdsRuling 1729).comment.contains "cumulative with similar effects"
#guard (sdsRuling 1730).comment.contains "X is 0 for the purpose of determining its mana value"

/- Rulings 1729 & 1730: Loot allows an additional land play cumulatively (two
additional-land effects = 3 lands per turn), and its {4}{G}{G}, {T} ability
treats {X} as 0 when checking mana value <= lands you control (e.g. Mikaeus,
the Lunarch `{X}{W}` has MV 1 with 1 Forest on board). -/
#guard
  let exploration := fromOracle ["Test Exploration", "{G}", "Enchantment", "You may play an additional land on each of your turns."]
  let g := addPermanent sdsMain lootExuberantExplorer ⟨0⟩ ⟨0⟩
  let g := addPermanent g exploration ⟨0⟩ ⟨0⟩
  let g := addToHand (addToHand (addToHand g forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let threeLandsOk := GameEvent.landsPlayed g.events g.turnNumber ⟨0⟩ == 3
  -- Ruling 1730: with 1 Forest and Mikaeus ({X}{W}, MV 1) on top of library, Loot can put Mikaeus into play!
  let g2 := addPermanent (addPermanent sdsMain lootExuberantExplorer ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let g2 := addToLibraryTop g2 mikaeusTheLunarch ⟨0⟩
  let g2 := withGreenMana g2 ⟨0⟩ 6
  let g2 := mustApply g2 ⟨0⟩ (.activate (namedPermanent g2 "Loot, Exuberant Explorer").id 0)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  let mik := (g2.objects.find? (fun o => o.name == "Mikaeus, the Lunarch")).get!
  let r1730 := (g2.apply ⟨0⟩ (.choosePermanents #[mik.id])).isOk
  threeLandsOk && r1730

end Mtg.Engine.SdsRulingTests.Part2

-- Merged from SdsOracleTests3.lean
/-
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Mogis, God of Slaughter` through `Torbran, Thane of Red Fell`), tagged with
their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sdsMain : Game :=
  skipTo started .precombatMain 40

private def sdsNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1731–1744 — Mogis, God of Slaughter
-/

#guard (sdsRuling 1731).comment.contains "Numeric mana symbols"
#guard (sdsRuling 1732).comment.contains "Mana symbols in the text boxes"
#guard (sdsRuling 1733).comment.contains "Hybrid mana symbols, monocolored hybrid mana symbols, and Phyrexian mana symbols"
#guard (sdsRuling 1734).comment.contains "as the ability resolves"
#guard (sdsRuling 1735).comment.contains "can't sacrifice a creature"
#guard (sdsRuling 1736).comment.contains "hybrid symbol that is both of those colors is counted just once"
#guard (sdsRuling 1737).comment.contains "always a creature card in other zones"
#guard (sdsRuling 1738).comment.contains "mana symbols in its mana cost won't be counted"
#guard (sdsRuling 1739).comment.contains "including the mana symbols in the mana cost of the God itself"
#guard (sdsRuling 1740).comment.contains "loses the type creature and the creature type God"
#guard (sdsRuling 1741).comment.contains "regardless of whether they're creatures"
#guard (sdsRuling 1742).comment.contains "removed from combat. It won't rejoin combat"
#guard (sdsRuling 1743).comment.contains "Counters put on a God remain on it while it's not a creature"
#guard (sdsRuling 1744).comment.contains "lose all abilities, its ability that causes it to stop being a creature still applies"

/- Rulings 1731, 1732, 1733, 1736, 1737, 1740, 1743, 1744:
Devotion to black and red ignores numeric symbols and text-box symbols, counts
hybrid `{B/R}` ONCE, counts Phyrexian `{B/P}`, keeps Mogis a creature card in
hand/graveyard/stack, strips Creature + God when devotion < 7, retains counters
when not a creature, and still makes Mogis non-creature even if a Layer 6 effect
causes Mogis to lose all abilities. -/
#guard
  let brHybrid := fromOracle ["Rakdos Hybrid", "{B/R}{B/R}", "Enchantment"]
  let phyBlack := fromOracle ["Phyrexian Charm", "{B/P}{B/P}", "Artifact"]
  let textOnly := fromOracle ["Text Box Red", "{5}", "Artifact", "{R}{R}{R}: Add {R}."]
  let loseAll := fromOracle ["Humility Blanket", "{3}{W}", "Enchantment", "Creatures lose all abilities."]
  let g0 := addToHand sdsMain mogisGodOfSlaughter ⟨0⟩
  -- 1737: always a creature card in hand regardless of devotion (0).
  let handIsCreature := g0.isCreature (handCardNamed g0 ⟨0⟩ "Mogis, God of Slaughter")
  -- On battlefield alone: devotion = 2 ({B}{R} from Mogis, numeric {2} ignored) < 7 -> NOT a creature, NOT a God!
  let g1 := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 textOnly ⟨0⟩ ⟨0⟩ -- {5} and text-box {R}{R}{R} don't count!
  let m1 := namedPermanent g1 "Mogis, God of Slaughter"
  let lowDevOk := !g1.isCreature m1 && !g1.hasSubtype m1 .god &&
    g1.hasType m1 .enchantment && g1.hasSupertype m1 .legendary
  -- Add Rakdos Hybrid ({B/R}{B/R} = +2, NOT +4!) and Phyrexian Charm ({B/P}{B/P} = +2) -> 2+2+2 = 6 < 7!
  let g6 := addPermanent (addPermanent g1 brHybrid ⟨0⟩ ⟨0⟩) phyBlack ⟨0⟩ ⟨0⟩
  let dev6NotCreature := !g6.isCreature (namedPermanent g6 "Mogis, God of Slaughter")
  -- Add one more {R} permanent -> devotion = 7 -> IS a creature and IS a God!
  let g7 := addPermanent g6 ragingGoblin ⟨0⟩ ⟨0⟩
  let m7 := namedPermanent g7 "Mogis, God of Slaughter"
  let dev7IsCreature := g7.isCreature m7 && g7.hasSubtype m7 .god
  -- 1743: +1/+1 counter placed on Mogis remains when devotion drops below 7.
  let gCtr := g7.addCounters m7 .plusOnePlusOne 2
  let gCtr := gCtr.destroyPermanent (namedPermanent gCtr "Raging Goblin")
  let ctrOk := !gCtr.isCreature (namedPermanent gCtr "Mogis, God of Slaughter") &&
    (namedPermanent gCtr "Mogis, God of Slaughter").status.plusOnePlusOne == 2
  -- 1744: losing all abilities in Layer 6 still leaves Mogis a non-creature in Layer 4 when devotion < 7!
  let gLose := addPermanent g1 loseAll ⟨1⟩ ⟨1⟩
  let loseAllOk := !gLose.isCreature (namedPermanent gLose "Mogis, God of Slaughter")
  handIsCreature && lowDevOk && dev6NotCreature && dev7IsCreature && ctrOk && loseAllOk

/- Rulings 1738 & 1739: with devotion 5 on board BEFORE Mogis enters:
- During ETB replacement (CR 614.12), Mogis's own `{B}{R}` is NOT counted (5 < 7),
  so "Other creatures you control enter with an additional +1/+1 counter on them."
  does NOT give Mogis a +1/+1 counter!
- After Mogis enters, Mogis's `{B}{R}` IS counted (5 + 2 = 7), so "Whenever a
  creature enters" DOES trigger! -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  let creaturesBonus := fromOracle ["ETB Counter Test", "{1}{W}", "Enchantment", "Other creatures you control enter with an additional +1/+1 counter on them."]
  let etbTrig := fromOracle ["Soul Sister Test", "{W}", "Enchantment", "Whenever a creature enters, you gain 1 life."]
  let g := addPermanent sdsMain devotion5 ⟨0⟩ ⟨0⟩
  let g := addPermanent g creaturesBonus ⟨0⟩ ⟨0⟩
  let g := addPermanent g etbTrig ⟨0⟩ ⟨0⟩
  let g := addToHand g mogisGodOfSlaughter ⟨0⟩
  let g := withBlackMana (withRedMana g ⟨0⟩ 3) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mogis, God of Slaughter").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let mogis := namedPermanent g "Mogis, God of Slaughter"
  g.isCreature mogis && mogis.status.plusOnePlusOne == 0 && (g.player ⟨0⟩).life == 21

/- Rulings 1735, 1741, 1742:
- Upkeep trigger still functions when Mogis is not a creature (1741) and deals 2
  damage if opponent controls no creatures to sacrifice (1735).
- If Mogis is attacking and stops being a creature mid-combat, it is removed
  from combat (CR 506.4) and stays out of combat even if devotion returns to 7 (1742). -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  -- 1735 & 1741: non-creature Mogis deals 2 damage on opponent's upkeep when opponent has no creatures.
  let gUpk := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let gUpk := passBoth (sdsNextUpkeep gUpk)
  let upkeepDmgOk := (gUpk.player ⟨1⟩).life == 18
  -- 1742: attacking Mogis loses devotion mid-combat -> removed from combat and doesn't rejoin.
  let gCmb := addPermanent (addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩) devotion5 ⟨0⟩ ⟨0⟩
  let gCmb := passBoth (skipTo gCmb .beginningOfCombat 40)
  let gCmb := mustApply gCmb ⟨0⟩ (.declareAttackers #[(namedPermanent gCmb "Mogis, God of Slaughter").id])
  let wasAtk := (namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := gCmb.destroyPermanent (namedPermanent gCmb "Five Red")
  let removedOk := !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := addPermanent gCmb devotion5 ⟨0⟩ ⟨0⟩
  let staysRemoved := gCmb.isCreature (namedPermanent gCmb "Mogis, God of Slaughter") &&
    !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  upkeepDmgOk && wasAtk && removedOk && staysRemoved

/-!
## 1745–1746 — Prosper, Tome-Bound
-/

#guard (sdsRuling 1745).comment.contains "pay all costs and follow all timing rules"
#guard (sdsRuling 1746).comment.contains "triggers whenever you play any cards from exile"

/- Rulings 1745 & 1746: Prosper's Mystic Arcanum exiles top card at end step
playable until end of your next turn (paying normal costs/timing); Pact Boon
triggers to create a Treasure whenever you play ANY card from exile (including
lands or cards exiled by another effect). -/
#guard
  let g := addPermanent sdsMain prosperTomeBound ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g ragingGoblin ⟨0⟩
  let g := passBoth (skipTo g .end 40)
  -- Raging Goblin is exiled at end step; advance to our next precombat main.
  let g := skipTo (sdsNextUpkeep (sdsNextUpkeep g)) .precombatMain 40
  let gobEx := (g.objects.find? (fun o => o.name == "Raging Goblin" && o.zone == .exile)).get!
  -- Cannot cast without paying mana (Ruling 1745: paying with empty pool reverses the cast).
  let gUnpaid := mustApply (mustApply g ⟨0⟩ (.cast gobEx.id)) ⟨0⟩ .pay
  let cantFree := gUnpaid.stack.isEmpty && !onBattlefield gUnpaid "Raging Goblin" &&
    gUnpaid.objects.any (fun o => o.name == "Raging Goblin" && o.zone == .exile)
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast gobEx.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let treasureCount := (g.permanentsOf ⟨0⟩).filter (fun o => g.hasSubtype o .treasure) |>.size
  cantFree && onBattlefield g "Raging Goblin" && treasureCount == 1

/-!
## 1747–1751 — Riku of Many Paths
-/

#guard (sdsRuling 1747).comment.contains "spell is modal if it has two or more options in a bulleted list"
#guard (sdsRuling 1748).comment.contains "Khans of Tarkir"
#guard (sdsRuling 1749).comment.contains "number of times you chose a mode for the modal spell you cast"
#guard (sdsRuling 1750).comment.contains "can't choose the same mode of Riku's triggered ability more than once"
#guard (sdsRuling 1751).comment.contains "pay all costs and follow all normal timing rules for cards played from exile"

/- Rulings 1747, 1749, 1750: casting a modal spell (Hull Breach, 1 mode chosen)
triggers Riku with X = 1; casting a non-modal spell (Shock) does NOT trigger
Riku; casting a modal spell with 2 modes chosen triggers Riku with X = 2 and
forbids picking the same Riku mode twice. -/
#guard
  let twoModeSpell := fromOracle [
    "Twin Choice", "{1}{U}", "Instant",
    "Choose two —",
    "• You gain 1 life.",
    "• You gain 2 life."
  ]
  let g0 := addPermanent sdsMain rikuOfManyPaths ⟨0⟩ ⟨0⟩
  -- Non-modal spell (Shock) does NOT trigger Riku.
  let gNonModal := addToHand (withRedMana g0 ⟨0⟩ 1) shock ⟨0⟩
  let gNonModal := mustApply gNonModal ⟨0⟩ (.cast (handCardNamed gNonModal ⟨0⟩ "Shock").id)
  let gNonModal := mustApply gNonModal ⟨0⟩ (.target (.player ⟨1⟩))
  let gNonModal := mustApply gNonModal ⟨0⟩ .pay
  let nonModalOk := gNonModal.stack.size == 1
  -- Modal spell with 2 modes chosen -> Riku allows up to 2 distinct modes (mode 1: +1/+1 & trample, mode 2: 1/1 Bird).
  let gMod := addToHand (withBlueMana g0 ⟨0⟩ 2) twoModeSpell ⟨0⟩
  let gMod := mustApply gMod ⟨0⟩ (.cast (handCardNamed gMod ⟨0⟩ "Twin Choice").id)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 0)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let gMod := mustApply gMod ⟨0⟩ .pay
  -- Riku trigger asks for modes (up to 2): pick mode 1 (+1/+1 & trample), reject repeating mode 1 (1750), pick mode 2 (Bird).
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let rejectDup := !(gMod.apply ⟨0⟩ (.chooseMode 1)).isOk
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 2)
  let gMod := Idle.settle gMod 20
  let riku := namedPermanent gMod "Riku of Many Paths"
  let birdOk := (gMod.permanentsOf ⟨0⟩).any (fun o => gMod.hasSubtype o .bird && gMod.hasFlying o)
  nonModalOk && rejectDup && riku.status.plusOnePlusOne == 1 && gMod.hasTrample riku && birdOk

/-!
## 1752–1754 — Rishkar, Peema Renegade
-/

#guard (sdsRuling 1752).comment.contains "Rishkar can be a target of its own triggered ability"
#guard (sdsRuling 1753).comment.contains "can't target the same creature twice"
#guard (sdsRuling 1754).comment.contains "any kind of counter on it"

/- Rulings 1752, 1753, 1754: Rishkar can target itself with its ETB (not twice),
and ANY counter (e.g. a shield counter, not just +1/+1) grants `{T}: Add {G}`. -/
#guard
  let g := addPermanent sdsMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.addCounters (namedPermanent g "Grizzly Bears") .shield 1
  let g := addToHand (withGreenMana g ⟨0⟩ 3) rishkarPeemaRenegade ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Rishkar, Peema Renegade").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let rish := namedPermanent g "Rishkar, Peema Renegade"
  -- 1753: cannot target Rishkar twice.
  let noDup := !(g.apply ⟨0⟩ (.targets #[.permanent rish.id, .permanent rish.id])).isOk
  -- 1752: Rishkar targets itself.
  let g := mustApply g ⟨0⟩ (.target (.permanent rish.id))
  let g := passBoth g
  -- 1754: Grizzly Bears (which only has a shield counter, no +1/+1) can tap for {G}!
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.tapForMana bears.id (.colored .green))
  noDup && (namedPermanent g "Rishkar, Peema Renegade").status.plusOnePlusOne == 1 &&
    (g.player ⟨0⟩).manaPool.green == 1

/-!
## 1755–1760 — Sen Triplets
-/

#guard (sdsRuling 1755).comment.contains "can't activate any abilities, including mana abilities"
#guard (sdsRuling 1756).comment.contains "Activated abilities are written in the form"
#guard (sdsRuling 1757).comment.contains "Triggered abilities are unaffected by Sen Triplets"
#guard (sdsRuling 1758).comment.contains "replacement effects"
#guard (sdsRuling 1759).comment.contains "can't activate abilities of cards in the target opponent's hand"
#guard (sdsRuling 1760).comment.contains "doesn't allow you to play more than one land during your turn"

/- Rulings 1755, 1757, 1759, 1760: Sen Triplets' upkeep trigger locks target
opponent from casting spells or activating ANY abilities (including mana
abilities!), reveals their hand, lets you play lands (still max 1/turn) and cast
spells from their hand, does NOT let you activate hand abilities of cards in
their hand, and leaves their triggered abilities unaffected. -/
#guard
  let g := addPermanent sdsMain senTriplets ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := emptyHand g ⟨1⟩
  let g := addToHand (addToHand (addToHand g plains ⟨1⟩) ragingGoblin ⟨1⟩) talonGatesOfMadara ⟨1⟩
  -- Advance to our next upkeep (skip opponent's turn, then our upkeep).
  let g := sdsNextUpkeep (sdsNextUpkeep g)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  -- Opponent's hand is revealed, opponent cannot cast spells or activate abilities (even tapping Forest for mana!).
  let rulesOk := g.handRevealedThisTurn ⟨1⟩ && g.cantCastSpellsThisTurn ⟨1⟩ &&
    g.cantActivateAbilitiesThisTurn ⟨1⟩ && g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ true &&
    g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ false
  let oppCantMana := !(g.apply ⟨1⟩ (.tapForMana (namedPermanent g "Forest").id (.colored .green))).isOk
  -- Advance to precombat main: player 0 plays Plains from opponent's hand, cannot play a second land (1760),
  -- casts Raging Goblin from opponent's hand, and cannot activate Talon Gates in opponent's hand (1759).
  let g := skipTo g .precombatMain 40
  let oppPlains := handCardNamed g ⟨1⟩ "Plains"
  let oppGob := handCardNamed g ⟨1⟩ "Raging Goblin"
  let oppTalon := handCardNamed g ⟨1⟩ "Talon Gates of Madara"
  let g := mustApply g ⟨0⟩ (.playLand oppPlains.id)
  let g := addToHand g forest ⟨0⟩
  let noExtraLand := !(g.apply ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)).isOk
  let g := withRedMana g ⟨0⟩ 5
  let noOppHandAct := !(g.apply ⟨0⟩ (.activate oppTalon.id 2)).isOk
  let g := mustApply g ⟨0⟩ (.cast oppGob.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  rulesOk && oppCantMana && noExtraLand && noOppHandAct &&
    onBattlefield g "Plains" && g.controllerOf (namedPermanent g "Plains") == some ⟨0⟩ &&
    onBattlefield g "Raging Goblin" && g.controllerOf (namedPermanent g "Raging Goblin") == some ⟨0⟩

/-!
## 1761 — Sheoldred, the Apocalypse
-/

#guard (sdsRuling 1761).comment.contains "choose the order that the triggered abilities will resolve in"

/- Ruling 1761: when both you and an opponent draw a card simultaneously,
Sheoldred's two triggers both belong to you, so you choose their order (and get
+2 life while opponent loses 2 life). -/
#guard
  let g := addPermanent sdsMain sheoldredTheApocalypse ⟨0⟩ ⟨0⟩
  let g := g.withBatch none (fun g => (g.draw ⟨0⟩ 1).draw ⟨1⟩ 1)
  let g := g.receivePriority ⟨0⟩
  let orderPrompt := g.pending == .chooseTriggerToStack ⟨0⟩ && g.waitingTriggers.size == 2
  let g := Idle.settle g 20
  orderPrompt && (g.player ⟨0⟩).life == 22 && (g.player ⟨1⟩).life == 18

/-!
## 1762–1763 — Sisay, Weatherlight Captain
-/

#guard (sdsRuling 1762).comment.contains "last known existence on the battlefield"
#guard (sdsRuling 1763).comment.contains "X is considered to be 0"

/- Rulings 1762 & 1763: Sisay gets +1/+1 for each color among other legendary
permanents you control; if Sisay leaves the battlefield before her search
ability resolves, it uses her last-known power; and `{X}` counts as 0 (so
Mikaeus `{X}{W}` has MV 1 < Sisay's power 2). -/
#guard
  -- 1762: Sisay (2/2) + Mogis (B/R -> +2/+2 -> 4/4) -> activate {W}{U}{B}{R}{G}, destroy Sisay before resolve -> LKI power 4 finds MV 3 (Loot)!
  let g := addPermanent (addPermanent sdsMain sisayWeatherlightCaptain ⟨0⟩ ⟨0⟩) mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let sisayBoosted := g.power (namedPermanent g "Sisay, Weatherlight Captain") == 4
  let g := addToLibraryTop (addToLibraryTop g lootExuberantExplorer ⟨0⟩) mikaeusTheLunarch ⟨0⟩
  let g := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Sisay, Weatherlight Captain").id 0)
  let g := mustApply g ⟨0⟩ .pay
  -- Destroy Sisay while ability is on the stack!
  let g := g.destroyPermanent (namedPermanent g "Sisay, Weatherlight Captain")
  let g := passBoth g
  -- Both Loot (MV 3 < LKI power 4) and Mikaeus ({X}{W} -> MV 1 < 4) are legal choices!
  -- (Mikaeus enters with X=0 as a 0/0 and immediately goes to the graveyard via SBA.)
  let lootCard := (g.objects.find? (fun o => o.name == "Loot, Exuberant Explorer")).get!
  let mikCard := (g.objects.find? (fun o => o.name == "Mikaeus, the Lunarch")).get!
  let gLoot := mustApply g ⟨0⟩ (.choosePermanents #[lootCard.id])
  let gMik := mustApply g ⟨0⟩ (.choosePermanents #[mikCard.id])
  sisayBoosted && onBattlefield gLoot "Loot, Exuberant Explorer" &&
    gMik.objects.any (fun o => o.name == "Mikaeus, the Lunarch" && o.zone == .graveyard ⟨0⟩)

/-!
## 403, 1764–1770 — Stella Lee, Wild Card
-/

#guard (sdsRuling 403).comment.contains "divides damage or distributes counters"
#guard (sdsRuling 1764).comment.contains "If Stella Lee was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (sdsRuling 1765).comment.contains "pay all costs and follow all normal timing rules for cards played from exile"
#guard (sdsRuling 1766).comment.contains "choose new ones"
#guard (sdsRuling 1767).comment.contains "copy will have the same mode or modes"
#guard (sdsRuling 1768).comment.contains "same value of X"
#guard (sdsRuling 1769).comment.contains "can't choose to pay any additional costs for the copy"
#guard (sdsRuling 1770).comment.contains "created on the stack, so it's not \"cast.\""

/- Rulings 1764, 1766, 1770: casting Stella Lee as spell #1 means the next spell
is spell #2 (triggering Stella's exile impulse); on spell #3 (Shock), tapping
Stella copies it on the stack (not cast, so cast triggers don't re-fire) and
both original + copy resolve (4 total damage). -/
#guard
  let g := addToHand (addToHand (addToHand sdsMain stellaLeeWildCard ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := withBlueMana (withRedMana g ⟨0⟩ 4) ⟨0⟩ 1
  -- Spell #1: Stella Lee (with haste so we can tap her on spell #3).
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Stella Lee, Wild Card").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Stella Lee, Wild Card").id #[Keyword.haste])
  -- Spell #2: Shock -> triggers Stella Lee's 2nd-spell impulse!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let secondExiled := g.objects.any (fun o => o.name == "Forest" && o.zone == .exile)
  -- Spell #3: Shock -> hold priority and tap Stella Lee to copy Shock!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let shockOnStack := g.stack.back!.objectId
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Stella Lee, Wild Card").id 0)
  let g := mustApply g ⟨0⟩ (.target (.card shockOnStack))
  let g := passBoth g -- resolve copy ability -> prompts to choose new targets (decline to keep opp)
  let g := mustApply g ⟨0⟩ .decline
  let g := Idle.settle g 20
  -- 3 shocks total dealt 6 damage -> opponent at 14 life; copy was NOT cast (spellsCast == 3).
  secondExiled && (g.player ⟨1⟩).life == 14 && GameEvent.spellsCast g.events g.turnNumber ⟨0⟩ == 3

/-!
## 76, 77, 107, 253–255, 1279, 1771 — Talon Gates of Madara
-/

#guard (sdsRuling 76).comment.contains "attacking or blocking creature that phases out is removed from combat"
#guard (sdsRuling 77).comment.contains "for as long as"
#guard (sdsRuling 107).comment.contains "remembered when they phase in"
#guard (sdsRuling 253).comment.contains "phase back in during their controller's untap step"
#guard (sdsRuling 254).comment.contains "treated as though they don't exist"
#guard (sdsRuling 255).comment.contains "doesn't cause any \"leaves the battlefield\" abilities"
#guard (sdsRuling 1279).comment.contains "Auras and Equipment attached to it also phase out"
#guard (sdsRuling 1771).comment.contains "If Talon Gates of Madara isn't still in your hand as that ability resolves, nothing happens"

/- Ruling 1771 & 254: activating Talon Gates of Madara's `{4}` hand ability puts
it onto the battlefield (triggering its ETB phase-out); if Talon Gates leaves
your hand before that ability resolves, nothing happens. -/
#guard
  let g0 := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 talonGatesOfMadara ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let tg := handCardNamed g0 ⟨0⟩ "Talon Gates of Madara"
  let gAct := mustApply g0 ⟨0⟩ (.activate tg.id 2)
  let gAct := mustApply gAct ⟨0⟩ .pay
  -- Normal resolution: Talon Gates enters the battlefield and phases out Grizzly Bears!
  let gNorm := passBoth gAct
  let gNorm := mustApply gNorm ⟨0⟩ (.target (.permanent (namedPermanent gNorm "Grizzly Bears").id))
  let gNorm := passBoth gNorm
  let normOk := onBattlefield gNorm "Talon Gates of Madara" &&
    !onBattlefield gNorm "Grizzly Bears" &&
    gNorm.objects.any (fun o => o.name == "Grizzly Bears" && o.status.phasedOut)
  -- Ruling 1771: if Talon Gates is discarded from hand before the ability resolves, nothing happens!
  let gDisc := (gAct.move tg.id (.graveyard ⟨0⟩) none (verb := some .discard)).1
  let gDisc := passBoth gDisc
  let leftHandNoOp := !onBattlefield gDisc "Talon Gates of Madara" &&
    gDisc.objects.any (fun o => o.name == "Talon Gates of Madara" && o.zone == .graveyard ⟨0⟩)
  normOk && leftHandNoOp

/-!
## 19, 20, 1555 — Tatyova, Benthic Druid
-/

/- Tatyova's Landfall triggers whenever a land enters under your control, gaining
1 life and drawing 1 card. -/
#guard
  let g := addPermanent sdsMain tatyovaBenthicDruid ⟨0⟩ ⟨0⟩
  let g := addToHand g island ⟨0⟩
  let handAfterPlay := (g.player ⟨0⟩).hand.size - 1
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Island").id)
  let g := passBoth g
  (g.player ⟨0⟩).life == 21 && (g.player ⟨0⟩).hand.size == handAfterPlay + 1

/-!
## 1772–1774 — Thada Adel, Acquisitor
-/

#guard (sdsRuling 1772).comment.contains "must search that player's library (and they must shuffle it)"
#guard (sdsRuling 1773).comment.contains "played using the normal timing rules for an artifact"
#guard (sdsRuling 1774).comment.contains "If you don't play the card before the turn ends, it simply remains exiled"

/- Rulings 1772–1774: Thada Adel has islandwalk; dealing combat damage searches
the damaged opponent's library for an artifact card, exiles it, shuffles their
library, and lets you play it until end of turn (not during combat without flash,
and it stays exiled if unplayed at end of turn). -/
#guard
  let oppRelic := fromOracle ["Opp Bauble", "{1}", "Artifact"]
  let g := addPermanent sdsMain thadaAdelAcquisitor ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToLibraryTop g oppRelic ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let thada := namedPermanent g "Thada Adel, Acquisitor"
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[thada.id])
  let g := passBoth g
  -- Islandwalk: Grizzly Bears cannot block Thada Adel!
  let cantBlock := !(g.apply ⟨1⟩ (.declareBlockers #[(bears.id, thada.id)])).isOk
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- combat damage -> Thada triggers
  let g := passBoth g -- resolve trigger -> search opponent's library!
  let relic := (g.objects.find? (fun o => o.name == "Opp Bauble")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  let exiledOk := g.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile)
  -- Ruling 1773: cannot cast sorcery-speed artifact during combat; CAN cast in postcombat main!
  let exObj := (g.objects.find? (fun o => o.name == "Opp Bauble" && o.zone == .exile)).get!
  let cantInCombat := !(withBlueMana g ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  let gMain := withBlueMana (skipTo g .postcombatMain 40) ⟨0⟩ 1
  let gCast := mustApply gMain ⟨0⟩ (.cast exObj.id)
  let gCast := mustApply gCast ⟨0⟩ .pay
  let gCast := passBoth gCast
  let castInMainOk := onBattlefield gCast "Opp Bauble" &&
    gCast.controllerOf (namedPermanent gCast "Opp Bauble") == some ⟨0⟩
  -- Ruling 1774: if not played before turn ends, it remains exiled and permission expires.
  let gNext := skipTo (sdsNextUpkeep (sdsNextUpkeep gMain)) .precombatMain 40
  let staysExiled := gNext.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile) &&
    !(withBlueMana gNext ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  cantBlock && exiledOk && cantInCombat && castInMainOk && staysExiled

/-!
## 1775–1777 — Torbran, Thane of Red Fell
-/

#guard (sdsRuling 1775).comment.contains "dealt by the same source as the original source of damage"
#guard (sdsRuling 1776).comment.contains "If all of the damage is prevented, Torbran's effect no longer applies"
#guard (sdsRuling 1777).comment.contains "divide the original amount before adding 2"

/- Rulings 1775–1777:
- Red spell (Shock) deals 2 + 2 = 4 damage to opponent; non-red source is unaffected.
- If all damage is prevented (prevent 2), Torbran's +2 does NOT apply (0 damage dealt).
- Trample: a 5/5 red creature with trample blocked by a 2/2 assigns 2 to blocker
  and 3 to defending player BEFORE adding 2 -> blocker takes 4, defender takes 5! -/
#guard
  let g := addPermanent sdsMain torbranThaneOfRedFell ⟨0⟩ ⟨0⟩
  -- 1775: Shock deals 4 damage to opponent (20 -> 16).
  let gShock := addToHand (withRedMana g ⟨0⟩ 1) shock ⟨0⟩
  let gShock := mustApply gShock ⟨0⟩ (.cast (handCardNamed gShock ⟨0⟩ "Shock").id)
  let gShock := mustApply gShock ⟨0⟩ (.target (.player ⟨1⟩))
  let gShock := mustApply gShock ⟨0⟩ .pay
  let gShock := passBoth gShock
  let shockOk := (gShock.player ⟨1⟩).life == 16
  -- 1776: preventing all 2 damage from Shock prevents Torbran's +2 (opponent stays at 20).
  let gPrev := g.createEffect
    (.prevention { id := { kind := .preventDamageGrantedBy, player := some ⟨1⟩ },
                   kind := .preventNextDamageToPlayer ⟨1⟩ 2 } .untilEndOfTurn)
  let gPrev := addToHand (withRedMana gPrev ⟨0⟩ 1) shock ⟨0⟩
  let gPrev := mustApply gPrev ⟨0⟩ (.cast (handCardNamed gPrev ⟨0⟩ "Shock").id)
  let gPrev := mustApply gPrev ⟨0⟩ (.target (.player ⟨1⟩))
  let gPrev := mustApply gPrev ⟨0⟩ .pay
  let gPrev := passBoth gPrev
  -- Opponent chooses to apply prevention first (preventing 2 -> 0 -> Torbran no longer applies!).
  let gPrev : Game :=
    match gPrev.pending with
    | .chooseReplacement p opts =>
      match opts.find? (fun (rid : ReplacementId) => rid.kind == .preventDamageGrantedBy) with
      | some rid => mustApply gPrev p (.chooseReplacement rid)
      | none => gPrev
    | _ => gPrev
  let prevOk := (gPrev.player ⟨1⟩).life == 20
  -- 1777: 5/5 red trample creature blocked by 2/2 assigns 2 to blocker, 3 to defender -> 4 to blocker, 5 to defender!
  let bigRed := fromOracle ["Red Trample Beast", "{3}{R}{R}", "Creature — Beast", "5/5", "Trample"]
  let gTr := addPermanent (addPermanent g bigRed ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gTr := passBoth (skipTo gTr .beginningOfCombat 40)
  let beast := namedPermanent gTr "Red Trample Beast"
  let bears := namedPermanent gTr "Grizzly Bears"
  let gTr := mustApply gTr ⟨0⟩ (.declareAttackers #[beast.id])
  let gTr := passBoth gTr
  let gTr := mustApply gTr ⟨1⟩ (.declareBlockers #[(bears.id, beast.id)])
  let gTr := passBoth gTr
  let gTr := Idle.settle gTr 20
  let trampleOk := !onBattlefield gTr "Grizzly Bears" && (gTr.player ⟨1⟩).life == 15 &&
    gTr.log.any (·.contains "Red Trample Beast deals 4 combat damage to Grizzly Bears") &&
    gTr.log.any (·.contains "Red Trample Beast tramples for 5 to Nissa")
  shockOk && prevOk && trampleOk

end Mtg.Engine.SdsRulingTests.Part3
