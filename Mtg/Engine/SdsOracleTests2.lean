import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 1)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Arcum Dagsson` through `Loot, Exuberant Explorer`), tagged with their ids in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests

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

end Mtg.Engine.SdsRulingTests
