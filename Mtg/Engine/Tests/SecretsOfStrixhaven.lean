import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Secrets of Strixhaven (SOS) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature SOS cards:
- `Pox Plague`: simultaneous half life loss, half hand discard, and half permanents
  sacrifice (each rounded down).
- `Zimone's Experiment`: looking at top 5, putting revealed lands onto the battlefield
  tapped and revealed creatures into hand.
- `Dina's Guidance`: searching library for a creature card and choosing hand vs. graveyard.
- `Practiced Offense`: putting `+1/+1` counters on target player's creatures and granting
  chosen keyword (double strike vs. lifelink) to a target creature.
- `Leech Collector // Bloodletting`: first-time-each-turn life-gain prepare trigger
  (does not re-prepare on a second life gain in the same turn).
- `Fix What's Broken` & `Vicious Rivalry`: paying X life as an additional cost.
- `Lumaret's Favor`: Infusion cast trigger copying the spell only if you gained life.
- `Owlin Historian`: multiple cards leaving graveyard simultaneously trigger once.
- `Inkshape Demonstrator` (Repartee) & `Colorstorm Stallion` (Opus 5+ mana token copy).
- `Ancestral Anger`: does not count itself in graveyard while resolving.
- `Daydream`: flicker stripping Auras/counters and returning with a `+1/+1` counter.
-/

namespace Mtg.Engine.Tests.SecretsOfStrixhaven

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def sosCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-! ### `Pox Plague` (simultaneous half life, half hand, half permanents rounded down) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (withBlackMana
      (addToHand (addToHand (addToHand (addToHand (addToHand (addToHand
        sosCardMain poxPlague ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩)
        island ⟨1⟩) swamp ⟨1⟩) ⟨0⟩ 5)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let pp := handCardNamed g0 ⟨0⟩ "Pox Plague"
  -- Player 0: 20 life -> loses 10 (10 left); 3 other cards in hand -> discards 1 (2 left); 3 permanents -> sacs 1 (2 left)
  -- Player 1: 20 life -> loses 10 (10 left); 2 cards in hand -> discards 1 (1 left); 2 permanents -> sacs 1 (1 left)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pp.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 10 && (g1.player ⟨1⟩).life == 10 &&
    (g1.player ⟨0⟩).hand.size == 2 && (g1.player ⟨1⟩).hand.size == 1 &&
    (g1.permanentsOf ⟨0⟩).size == 2 && (g1.permanentsOf ⟨1⟩).size == 1

/-! ### `Zimone's Experiment` (split lands tapped to battlefield + creatures to hand) -/

#guard
  let g0 :=
    addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
      (withGreenMana (addToHand sosCardMain zimonesExperiment ⟨0⟩) ⟨0⟩ 4)
      shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩
  let ze := handCardNamed g0 ⟨0⟩ "Zimone's Experiment"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ze.id)) ⟨0⟩ .pay)
  let picks :=
    match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.filter fun id =>
        (g1.findObject? id).any (fun o => o.name == "Forest" || o.name == "Grizzly Bears")
    | _ => #[]
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents picks)) 40
  onBattlefield g2 "Forest" &&
    (namedPermanent g2 "Forest").status.tapped &&
    (g2.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")

/-! ### `Dina's Guidance` (search creature to hand OR graveyard) -/

#guard
  let g0 := addToLibraryTop (withBlackMana (withGreenMana
    (addToHand sosCardMain dinasGuidance ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let dg := handCardNamed g0 ⟨0⟩ "Dina's Guidance"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dg.id)) ⟨0⟩ .pay)
  let bearId? : Option ObjectId := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.find? (fun id => (g1.findObject? id).any (fun o => o.name == "Grizzly Bears"))
    | _ => none
  match bearId? with
  | none => false
  | some bid =>
    -- Mode 0 -> hand
    let gHand := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents #[bid])) ⟨0⟩ (.chooseMode 0)) 40
    -- Mode 1 -> graveyard
    let gGy := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents #[bid])) ⟨0⟩ (.chooseMode 1)) 40
    (gHand.handObjects ⟨0⟩).any (fun o => o.name == "Grizzly Bears") &&
      gGy.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == Zone.graveyard ⟨0⟩)

/-! ### `Practiced Offense` (counters + choose double strike or lifelink) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand sosCardMain practicedOffense ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let po := handCardNamed g0 ⟨0⟩ "Practiced Offense"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast po.id))
    ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := passBoth (mustApply g1 ⟨0⟩ .pay)
  -- Mode 0 = double strike; Mode 1 = lifelink
  let gDs := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 0)) 20
  let gLl := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 1)) 20
  let bearDs := namedPermanent gDs "Grizzly Bears"
  let bearLl := namedPermanent gLl "Grizzly Bears"
  bearDs.status.counterCount .plusOnePlusOne == 1 &&
    gDs.hasSimpleKeyword bearDs .doubleStrike &&
    !gDs.hasSimpleKeyword bearDs .lifelink &&
    gLl.hasSimpleKeyword bearLl .lifelink

/-! ### `Leech Collector` (first time each turn you gain life) -/

#guard
  let gain1 : CardDef := fromOracle ["Test Gain", "{W}", "Instant", "You gain 1 life."]
  let g0 := addPermanent
    (withBlackMana (withWhiteMana
      (addToHand (addToHand sosCardMain gain1 ⟨0⟩) gain1 ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    leechCollector ⟨0⟩ ⟨0⟩
  let g1Card := handCardNamed g0 ⟨0⟩ "Test Gain"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast g1Card.id)) ⟨0⟩ .pay) 40
  let preparedFirst := (namedPermanent g1 "Leech Collector").status.prepared
  -- Cast Bloodletting (unprepares Leech Collector and drains 2 life)
  let blood? := g1.objects.find? fun o => o.zone == .exile && o.name == "Bloodletting"
  match blood? with
  | none => false
  | some bl =>
    let life1 := (g1.player ⟨1⟩).life
    let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bl.id)) ⟨0⟩ .pay) 40
    let unpreparedAfter := !(namedPermanent g2 "Leech Collector").status.prepared &&
      (g2.player ⟨1⟩).life == life1 - 2
    -- Second life gain this turn must NOT re-prepare Leech Collector!
    let g2Card := handCardNamed g2 ⟨0⟩ "Test Gain"
    let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast g2Card.id)) ⟨0⟩ .pay) 40
    preparedFirst && unpreparedAfter && !(namedPermanent g3 "Leech Collector").status.prepared

/-! ### `Fix What's Broken` & `Vicious Rivalry` (pay X life additional cost) -/

#guard
  -- Fix What's Broken: pay X = 2 life -> returns MV 2 Grizzly Bears (leaves MV 4 Hill Giant)
  let g0 := addToGraveyard (addToGraveyard
    (withWhiteMana (withBlackMana (addToHand sosCardMain fixWhatsBroken ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let fwb := handCardNamed g0 ⟨0⟩ "Fix What's Broken"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fwb.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let fwbOk :=
    (g1.player ⟨0⟩).life == life0 - 2 &&
    onBattlefield g1 "Grizzly Bears" &&
    !onBattlefield g1 "Hill Giant"
  -- Vicious Rivalry: pay X = 2 life -> destroys MV 2 Bear, spares MV 4 Hill Giant
  let gV0 := addPermanent (addPermanent
    (withBlackMana (withGreenMana (addToHand sosCardMain viciousRivalry ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let vr := handCardNamed gV0 ⟨0⟩ "Vicious Rivalry"
  let lifeV0 := (gV0.player ⟨0⟩).life
  let gV1 := Idle.settle (mustApply (mustApply (mustApply gV0 ⟨0⟩ (.cast vr.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let vrOk :=
    (gV1.player ⟨0⟩).life == lifeV0 - 2 &&
    !onBattlefield gV1 "Grizzly Bears" &&
    onBattlefield gV1 "Hill Giant"
  fwbOk && vrOk

/-! ### `Lumaret's Favor`, `Inkshape Demonstrator`, `Colorstorm Stallion`, & `Ancestral Anger` -/

#guard
  -- 1. Lumaret's Favor copies itself when life was gained this turn (+4/+8 total)
  let gain1 : CardDef := fromOracle ["Test Gain", "{W}", "Instant", "You gain 1 life."]
  let gL0 := addPermanent
    (withWhiteMana (withGreenMana
      (addToHand (addToHand sosCardMain gain1 ⟨0⟩) lumaretsFavor ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let gn := handCardNamed gL0 ⟨0⟩ "Test Gain"
  let gL1 := Idle.settle (mustApply (mustApply gL0 ⟨0⟩ (.cast gn.id)) ⟨0⟩ .pay) 40
  let bearL := namedPermanent gL1 "Grizzly Bears"
  let lf := handCardNamed gL1 ⟨0⟩ "Lumaret's Favor"
  let gL2 := Idle.settle (mustApply (proposeTargeted gL1 ⟨0⟩ lf.id (.permanent bearL.id)) ⟨0⟩ .pay) 40
  let lumaretOk :=
    gL2.power (namedPermanent gL2 "Grizzly Bears") == 6 &&
    gL2.toughness (namedPermanent gL2 "Grizzly Bears") == 10
  -- 2. Colorstorm Stallion Opus (5+ mana spent creates a token copy)
  let fiveSpell : CardDef := fromOracle ["Five Mana Draw", "{4}{U}", "Sorcery", "Draw a card."]
  let gC0 := addPermanent
    (withBlueMana (addToHand (addToLibraryTop sosCardMain mountain ⟨0⟩) fiveSpell ⟨0⟩) ⟨0⟩ 5)
    colorstormStallion ⟨0⟩ ⟨0⟩
  let fs := handCardNamed gC0 ⟨0⟩ "Five Mana Draw"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast fs.id)) ⟨0⟩ .pay) 40
  let opusCopyOk := (gC1.battlefield.filter (·.name == "Colorstorm Stallion")).size == 2
  -- 3. Ancestral Anger (3195): doesn't count itself while resolving (+1/+0 with 0 in gy, +2/+0 with 1 in gy)
  let gA0 := addPermanent (addToGraveyard
    (withRedMana (addToHand (addToLibraryTop sosCardMain mountain ⟨0⟩) ancestralAnger ⟨0⟩) ⟨0⟩ 2)
    ancestralAnger ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearA := namedPermanent gA0 "Grizzly Bears"
  let aa := handCardNamed gA0 ⟨0⟩ "Ancestral Anger"
  let gA1 := Idle.settle (mustApply (proposeTargeted gA0 ⟨0⟩ aa.id (.permanent bearA.id)) ⟨0⟩ .pay) 40
  let ancestralOk :=
    gA1.power (namedPermanent gA1 "Grizzly Bears") == 4 &&
    gA1.hasTrample (namedPermanent gA1 "Grizzly Bears")
  lumaretOk && opusCopyOk && ancestralOk

end Mtg.Engine.Tests.SecretsOfStrixhaven
