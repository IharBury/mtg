import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Agent
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternities

/-! ## Consolidated from `SecretsOfStrixhaven.lean` -/

section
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

/-! ### `Great Hall of the Biblioplex` (`.objects`-scoped trigger grant + `Agent.choose` no-op guard) & `StateIndex` X-event flag -/

#guard
  -- 1. Animating Great Hall of the Biblioplex makes it a 2/4 Wizard creature land with an
  --    `.objects`-scoped cast trigger that still fires on instant/sorcery spells (+1/+0).
  -- 2. Once already a creature, `Agent.choose` must NOT re-activate its conditional
  --    `{5}: If this land isn't a creature, ...` ability (preventing mana-burning stall loops).
  let instantGain : CardDef := fromOracle ["Biblioplex Test Instant", "{U}", "Instant", "You gain 1 life."]
  let g0 :=
    withBlueMana
      (addToHand (addPermanent sosCardMain greatHallOfTheBiblioplex ⟨0⟩ ⟨0⟩) instantGain ⟨0⟩)
      ⟨0⟩ 6
  let gh0 := namedPermanent g0 "Great Hall of the Biblioplex"
  let animIdx := ((g0.activatedAbilitiesOf gh0).findIdx? (fun ab => !ab.isManaAbility)).getD 0
  let gAnim := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gh0.id animIdx)) ⟨0⟩ .pay) 40
  let gh1 := namedPermanent gAnim "Great Hall of the Biblioplex"
  let animOk :=
    gAnim.isLand gh1 && gAnim.isCreature gh1 && gAnim.hasSubtype gh1 .wizard &&
    gAnim.power gh1 == 2 && gAnim.toughness gh1 == 4
  -- Casting an instant triggers the `.objects`-scoped Layer-6 granted +1/+0 trigger.
  let instCard := handCardNamed gAnim ⟨0⟩ "Biblioplex Test Instant"
  let gCast := Idle.settle (mustApply (mustApply gAnim ⟨0⟩ (.cast instCard.id)) ⟨0⟩ .pay) 40
  let gh2 := namedPermanent gCast "Great Hall of the Biblioplex"
  let triggerOk :=
    gCast.power gh2 == 3 && gCast.toughness gh2 == 4 &&
    (gCast.player ⟨0⟩).life == (gAnim.player ⟨0⟩).life + 1
  -- With 6 untapped lands on an already-animated Great Hall board: Agent must NOT re-activate animIdx.
  let gRichEmpty :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
      gCast island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩
  let actEmpty := Agent.choose gRichEmpty ⟨0⟩
  let noLoopEmptyOk := match actEmpty with
    | some (.activate id idx) => !(id == gh2.id && idx == animIdx)
    | _ => true
  let gRichSpell := addToHand (addPermanent (addPermanent gRichEmpty forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let actSpell := Agent.choose gRichSpell ⟨0⟩
  let bearHand := handCardNamed gRichSpell ⟨0⟩ "Grizzly Bears"
  let castsSpellInsteadOk := match actSpell with
    | some (.cast id) => id == bearHand.id
    | _ => false
  -- 3. `StateIndex.hasChosenXEvent` fast path in `Game.chosenXOf?`:
  --    clean game has `hasChosenXEvent = false` (`chosenXOf? = none`);
  --    casting an X-spell sets `hasChosenXEvent = true` and `chosenXOf?` returns `some 3`.
  let xSpell : CardDef := fromOracle ["Test X Gain", "{X}{U}", "Sorcery", "You gain X life."]
  let cleanXOk := !sosCardMain.stateIndex.hasChosenXEvent && (sosCardMain.chosenXOf? ⟨999⟩).isNone
  let gX0 := withBlueMana (addToHand sosCardMain xSpell ⟨0⟩) ⟨0⟩ 4
  let xCard := handCardNamed gX0 ⟨0⟩ "Test X Gain"
  let gX1 := mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xCard.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay
  let chosenXOk :=
    match (gX1.zoneObjects .stack)[0]? with
    | some stackSpell => gX1.stateIndex.hasChosenXEvent && gX1.chosenXOf? stackSpell.id == some 3
    | none => false
  animOk && triggerOk && noLoopEmptyOk && castsSpellInsteadOk && cleanXOk && chosenXOk

end Mtg.Engine.Tests.SecretsOfStrixhaven
end

/-! ## Consolidated from `SecretsOfStrixhavenCommander.lean` -/

section
/-!
# Secrets of Strixhaven Commander (SOC) card & mechanic smoke tests

Live `Game` checks exercising signature SOC cards and mechanics:
- **`Serra Paragon`**: once-per-turn land play or permanent cast (MV ≤ 3) from graveyard,
  granting `"When this permanent is put into a graveyard from the battlefield, exile it
  and you gain 2 life."`, and blocking a second graveyard play in the same turn.
- **`Raffine's Guidance`**: casting an Aura from your graveyard for its `{2}{W}` self-alt cost.
- **`Quintorius, Loremaster`**: exiling a noncreature, nonland card from graveyard +
  creating a 3/2 Spirit, then sacrificing the Spirit to cast the exiled card free with a
  bottom-of-library replacement instead of graveyard.
- **`Ao, the Dawn Sky`**: dies trigger looking at top 7 and enforcing total MV ≤ 4 cap
  on selected nonland permanent cards.
- **`Armored Skyhunter`**: attack trigger looking at top 6, putting an Equipment onto
  the battlefield, and optionally attaching it to a creature you control.
- **`Forgotten Ancient`**: cast trigger putting `+1/+1` counters and upkeep trigger
  moving a chosen count `0..N` of `+1/+1` counters onto another creature.
- **`Yavimaya Bloomsage // Channel`**: prepare spell `Channel` installing
  `payLifeForColorlessAsManaAbility` (paying life for `{C}`, blocked at 0 life).
- **`Millikin`**: `{T}, Mill a card: Add {C}` milling a card as activation cost (blocked
  on empty library).
- **`Elementalist's Palette`**: gaining 2 charge counters on casting an X-spell, and
  restricting charge-counter `{C}` mana to costs containing `{X}`.
- **`Open the Way`**: enforcing `maxXValue` equal to number of players in the game.
- **`Nils, Discipline Enforcer`**: attack tax `{1}` per counter on attacking creatures.
- **`Breena, the Demagogue`**: 3-player game triggering when attacking an opponent who
  has more life than another opponent.
- **`Defacing Duskmage // Vandal's Edit`**: opponent drawing their second card prepares
  `Defacing Duskmage` even if it entered after the first draw.
-/

namespace Mtg.Engine.Tests.SecretsOfStrixhavenCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def socCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def skipToStepPending (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipToStepPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then panic! "game over while skipping"
    else if g.step == st && g.pending != .none then g
    else skipToStepPending (applyIdle g) st n

private def advanceToUpkeep (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .upkeep 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .upkeep 160

/-! ### `Serra Paragon` (once-per-turn graveyard permanent + die-exile-gain-2 trigger) -/

#guard
  let g0 := addPermanent (addToGraveyard (addToGraveyard
    (withGreenMana (withRedMana (addToHand socCardMain lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) serraParagon ⟨0⟩ ⟨0⟩
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Hill Giant has MV 4 (> 3) -> cannot be cast via Serra Paragon
  let mv4Blocked :=
    match g0.apply ⟨0⟩ (.cast giantGy.id) with
    | .error _ => true
    | .ok _ => false
  -- Grizzly Bears has MV 2 (≤ 3) -> casts from graveyard and gets die-exile-gain-2 trigger!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bearGy.id)) ⟨0⟩ .pay) 40
  -- Second graveyard permanent (add another Bear to GY) is blocked this turn (once each turn)!
  let g1b := addToGraveyard g1 grizzlyBears ⟨0⟩
  let bearGy2 := namedGraveyardCard g1b ⟨0⟩ "Grizzly Bears"
  let secondBlocked :=
    match g1b.apply ⟨0⟩ (.cast bearGy2.id) with
    | .error _ => true
    | .ok _ => false
  -- Bolt the battlefield Grizzly Bears -> dies -> trigger exiles it and gains 2 life (20 -> 22)!
  let bearBf := namedPermanent g1 "Grizzly Bears"
  let bolt := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bearBf.id))) ⟨0⟩ .pay) 40
  mv4Blocked && secondBlocked && (g2.player ⟨0⟩).life == 22 &&
    g2.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears")

/-! ### `Raffine's Guidance` (self-graveyard alternative cost `{2}{W}`) -/

#guard
  let g0 := addPermanent (addToGraveyard (withWhiteMana socCardMain ⟨0⟩ 3) raffinesGuidance ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let rg := namedGraveyardCard g0 ⟨0⟩ "Raffine's Guidance"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rg.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  onBattlefield g1 "Raffine's Guidance" &&
    g1.power (namedPermanent g1 "Grizzly Bears") == 3 &&
    g1.toughness (namedPermanent g1 "Grizzly Bears") == 3

/-! ### `Quintorius, Loremaster` (linked exile + bottom-of-library on graveyard replacement) -/

#guard
  let g0 := addPermanent (addToGraveyard
    (withWhiteMana (withRedMana socCardMain ⟨0⟩ 2) ⟨0⟩ 2)
    shock ⟨0⟩) quintoriusLoremaster ⟨0⟩ ⟨0⟩
  let shGy := namedGraveyardCard g0 ⟨0⟩ "Shock"
  -- Advance to end step: Quintorius exiles Shock from graveyard and creates a 3/2 Spirit!
  let gEnd := skipToStepPending g0 .end 60
  let gEx := Idle.settle (mustApply gEnd ⟨0⟩ (.target (.card shGy.id))) 40
  let exiledOk := gEx.objects.any (fun o => o.zone == .exile && o.name == "Shock") &&
    onBattlefield gEx "Spirit"
  -- Advance to player 0's next main phase and activate Quintorius's `{1}{R}{W}, {T}, Sacrifice a Spirit` ability
  let gNext0 := skipTo (passBoth gEx) .precombatMain 160
  let gNext := if gNext0.activePlayer == ⟨0⟩ then gNext0 else skipTo (passBoth gNext0) .precombatMain 160
  let gReady := withWhiteMana (withRedMana gNext ⟨0⟩ 2) ⟨0⟩ 2
  let quint := namedPermanent gReady "Quintorius, Loremaster"
  let spir := namedPermanent gReady "Spirit"
  let shEx := (gReady.objects.find? fun o => o.zone == .exile && o.name == "Shock").get!
  let gAct1 := mustApply (mustApply gReady ⟨0⟩ (.activate quint.id 0)) ⟨0⟩ (.target (.card shEx.id))
  -- CR 601.2g mana payment precedes sacrifice cost
  let gAct2 := Idle.settle (mustApply (mustApply gAct1 ⟨0⟩ .pay) ⟨0⟩ (.sacrifice spir.id)) 40
  -- Cast the exiled Shock free -> resolves dealing 2 damage AND goes to bottom of library instead of graveyard!
  let shPlay := (gAct2.objects.find? fun o => o.zone == .exile && o.name == "Shock").get!
  let gCast := Idle.settle (mustApply (mustApply gAct2 ⟨0⟩ (.cast shPlay.id)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  exiledOk && (gCast.player ⟨1⟩).life == 18 &&
    !(gCast.objects.any fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Shock") &&
    gCast.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Shock")

/-! ### `Ao, the Dawn Sky` (total mana value ≤ 4 cap on top-7 battlefield picks) -/

#guard
  let g0 := addPermanent
    (addToLibraryTop (addToLibraryTop (addToLibraryTop
      (withBlackMana (addToHand socCardMain
        (fromOracle ["Kill Ao", "{B}", "Instant", "Destroy target creature."]) ⟨0⟩) ⟨0⟩ 1)
      hillGiant ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩)
    aoTheDawnSky ⟨0⟩ ⟨0⟩
  let ao := namedPermanent g0 "Ao, the Dawn Sky"
  let ka := handCardNamed g0 ⟨0⟩ "Kill Ao"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ka.id)) ⟨0⟩ (.target (.permanent ao.id))) ⟨0⟩ .pay)
  -- Choose mode 0 (look at top 7, put nonland permanents with total MV ≤ 4 onto battlefield)
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.chooseMode 0))
  match g2.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
    let giant? := spec.candidates.find? fun id => (g2.findObject? id).any (·.name == "Hill Giant")
    let bears := spec.candidates.filter fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
    -- Picking Hill Giant (MV 4) + Grizzly Bears (MV 2) = MV 6 > 4 must be rejected!
    let over4Rejected :=
      match giant?, bears[0]? with
      | some gid, some bid =>
        match g2.apply ⟨0⟩ (.choosePermanents #[gid, bid]) with
        | .error _ => true
        | .ok _ => false
      | _, _ => false
    -- Picking two Grizzly Bears (MV 2 + 2 = 4 ≤ 4) succeeds!
    let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents (bears.extract 0 2))) 40
    over4Rejected && (g3.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  | _ => false

/-! ### `Armored Skyhunter` (optional Equipment attach from top 6) -/

#guard
  let sword : CardDef :=
    fromOracle ["Test Sword", "{2}", "Artifact — Equipment", "Equipped creature gets +2/+2.", "Equip {2}"]
  let g0 := addPermanent (addToLibraryTop socCardMain sword ⟨0⟩) armoredSkyhunter ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 60
  let sky := namedPermanent gAtk "Armored Skyhunter"
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[sky.id] (some ⟨1⟩)))
  match g1.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
    let sw? := spec.candidates.find? fun id => (g1.findObject? id).any (·.name == "Test Sword")
    match sw? with
    | some sid =>
      let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[sid])
      -- Attach Test Sword onto Armored Skyhunter
      let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[sky.id])) 40
      let swBf := namedPermanent g3 "Test Sword"
      let skyBf := namedPermanent g3 "Armored Skyhunter"
      swBf.attachedTo == some skyBf.id && g3.power skyBf == 5 && g3.toughness skyBf == 5
    | none => false
  | _ => false

/-! ### `Forgotten Ancient` (`moveAnyNumber` `+1/+1` counters at upkeep) -/

#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand (addToHand socCardMain shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2)
    forgottenAncient ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  let sh2 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  let twoCounters := (namedPermanent g4 "Forgotten Ancient").status.counterCount .plusOnePlusOne == 2
  -- Advance to player 0's upkeep: accept moving counters, choose count = 2 onto Grizzly Bears
  let gUp := advanceToUpkeep g4 ⟨0⟩
  let g5 := passBoth gUp
  let g6 := mustApply g5 ⟨0⟩ .accept
  let g8 := Idle.settle (mustApply g6 ⟨0⟩ (.chooseMode 2)) 40
  twoCounters &&
    (namedPermanent g8 "Forgotten Ancient").status.counterCount .plusOnePlusOne == 0 &&
    (namedPermanent g8 "Grizzly Bears").status.counterCount .plusOnePlusOne == 2

/-! ### `Yavimaya Bloomsage // Channel` (`payLifeForColorlessAsManaAbility`) -/

#guard
  let g0 := addPermanent (withGreenMana socCardMain ⟨0⟩ 6) yavimayaBloomsage ⟨0⟩ ⟨0⟩
  -- Prepare Yavimaya Bloomsage (or put it prepared directly) and cast its Channel prepare copy
  let yb := namedPermanent g0 "Yavimaya Bloomsage"
  let gPrep := g0.becomePrepared yb
  let chanCopy := (gPrep.objects.find? fun o => o.zone == .exile && o.name == "Channel").get!
  let g1 := Idle.settle (mustApply (mustApply gPrep ⟨0⟩ (.cast chanCopy.id)) ⟨0⟩ .pay) 40
  -- Pay 3 life to add {C}{C}{C}!
  let g2 := mustApply g1 ⟨0⟩ (.payLifeForColorless 3)
  (g2.player ⟨0⟩).life == 17 && (g2.player ⟨0⟩).manaPool.colorless == 3

/-! ### `Millikin` (`{T}, Mill a card: Add {C}`, CR 605.1a non-mana ability using stack) -/

#guard
  let g0 := addPermanent (addToLibraryTop socCardMain forest ⟨0⟩) millikin ⟨0⟩ ⟨0⟩
  let mil := namedPermanent g0 "Millikin"
  let libBefore := (g0.player ⟨0⟩).library.size
  -- Per 6 Nov 2026 CR 605.1a, library-moving costs/effects make Millikin use the stack
  let gAct := mustApply g0 ⟨0⟩ (.activate mil.id 0)
  let onStack := !gAct.stack.isEmpty && (gAct.player ⟨0⟩).library.size == libBefore - 1
  let g1 := passBoth gAct
  onStack && (g1.player ⟨0⟩).manaPool.colorless == 1 &&
    g1.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Forest")

/-! ### `Elementalist's Palette` (charge counters + `{X}`-only mana spend restriction) -/

#guard
  let g0 := addPermanent
    (withGreenMana (addToHand (addToHand socCardMain goldveinHydra ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 2)
    elementalistsPalette ⟨0⟩ ⟨0⟩
  let hyd := handCardNamed g0 ⟨0⟩ "Goldvein Hydra"
  -- Cast Goldvein Hydra with X = 1 -> Elementalist's Palette gains 2 charge counters!
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hyd.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  let pal := namedPermanent g1 "Elementalist's Palette"
  let gained2 := pal.status.counterCount .charge == 2
  -- Tap Palette ability 1 -> adds 2 restricted {C} (only for costs containing {X})
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility pal.id 1 #[.colorless, .colorless])
  -- Cannot spend that {C} to cast Grizzly Bears (no {X} in cost): casting is reversed (CR 601.2 / 734.1)
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := withGreenMana g2 ⟨0⟩ 1
  let nonXBlocked :=
    match (mustApply g3 ⟨0⟩ (.cast bear.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty && (gRev.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  -- CAN spend that {C}{C} + {G} to cast another Goldvein Hydra with X = 2!
  let g4 := addToHand g3 goldveinHydra ⟨0⟩
  let hyd2 := handCardNamed g4 ⟨0⟩ "Goldvein Hydra"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast hyd2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let xPaidOk := (g5.battlefield.filter (·.name == "Goldvein Hydra")).size == 2
  gained2 && nonXBlocked && xPaidOk

/-! ### `Open the Way` (`maxXValue` = number of players in the game) -/

#guard
  let g0 := withGreenMana (addToHand socCardMain openTheWay ⟨0⟩) ⟨0⟩ 6
  let otw := handCardNamed g0 ⟨0⟩ "Open the Way"
  let g1 := mustApply g0 ⟨0⟩ (.cast otw.id)
  -- 2-player game: X = 3 exceeds maxXValue (2) and is rejected, while X = 2 is accepted!
  let x3Blocked :=
    match g1.apply ⟨0⟩ (.chooseX 3) with
    | .error _ => true
    | .ok _ => false
  let x2Allowed :=
    match g1.apply ⟨0⟩ (.chooseX 2) with
    | .ok _ => true
    | .error _ => false
  x3Blocked && x2Allowed

/-! ### `Nils, Discipline Enforcer` (attack tax `{1}` per counter on attacking creature) -/

#guard
  let g0 := addPermanent (addPermanent socCardMain grizzlyBears ⟨0⟩ ⟨0⟩)
    nilsDisciplineEnforcer ⟨1⟩ ⟨1⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addCounters bear0 .plusOnePlusOne 2 |>.receivePriority ⟨0⟩
  let gAtk := skipToPending g1 .declareAttackers 60
  let bear := namedPermanent gAtk "Grizzly Bears"
  -- 0 mana cannot pay Nils's {2} attack tax; 2 mana succeeds!
  let taxBlocked :=
    match gAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩)) with
    | .error _ => true
    | .ok _ => false
  let gPaid := mustApply (withWhiteMana gAtk ⟨0⟩ 2) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  taxBlocked && (namedPermanent gPaid "Grizzly Bears").status.attacking

/-! ### `Breena, the Demagogue` (3-player `moreLifeThanAnotherOpponent`) -/

#guard
  let deck := Array.replicate 40 forest
  let cfg : StartConfig := {
    seats := #[{ name := "P0", deck }, { name := "P1", deck }, { name := "P2", deck }]
    format := .limited
    seed := 20260901
    startingPlayer := some 0
  }
  let gStart :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  let g0 := addPermanent (addPermanent gStart breenaTheDemagogue ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  -- Give P1 more life (22) than P2 (18)
  let g1 := { g0 with
    players := g0.players.map fun pl =>
      if pl.id == ⟨1⟩ then { pl with life := 22 }
      else if pl.id == ⟨2⟩ then { pl with life := 18 }
      else pl }
  let handBefore := (g1.player ⟨0⟩).hand.size
  let gAtk := skipToPending g1 .declareAttackers 60
  let bear := namedPermanent gAtk "Grizzly Bears"
  let g2 := mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let g3 := Idle.settle g2 40
  -- P0 drew 1 card AND put two +1/+1 counters on a creature they control!
  let totalPlusOnes :=
    (g3.permanentsOf ⟨0⟩).foldl (fun acc o => acc + o.status.counterCount .plusOnePlusOne) 0
  (g3.player ⟨0⟩).hand.size == handBefore + 1 && totalPlusOnes == 2

/-! ### `Defacing Duskmage // Vandal's Edit` (opponent's 2nd draw prepares it) -/

#guard
  let g0 := addPermanent
    (withBlueMana (addToHand socCardMain (fromOracle ["Draw Two Test", "{1}{U}", "Sorcery", "Target player draws two cards."]) ⟨0⟩) ⟨0⟩ 2)
    defacingDuskmage ⟨0⟩ ⟨0⟩
  let dt := handCardNamed g0 ⟨0⟩ "Draw Two Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (namedPermanent g1 "Defacing Duskmage").status.prepared &&
    g1.objects.any (fun o => o.zone == .exile && o.name == "Vandal's Edit")

end Mtg.Engine.Tests.SecretsOfStrixhavenCommander
end

/-! ## Consolidated from `SecretsOfStrixhavenMysticalArchive.lean` -/

section
/-!
# Secrets of Strixhaven Mystical Archive (SOA) card & mechanic smoke tests

Live `Game` checks exercising signature SOA cards not already covered in
`SoaOracleTests2` and `SoaOracleTests3`:
- **`Royal Treatment`**: hexproof until end of turn, Royal Role token (`+1/+1` and
  `ward {1}`), ward enforcement, and CR 704.5z Role SBA replacing Royal Role when
  `Monstrous Rage` attaches a Monster Role under the same controller.
- **`Brotherhood's End`**: mode 0 (3 damage to each creature and planeswalker) and
  mode 1 (destroy artifacts with MV ≤ 3, sparing MV 4 artifacts).
- **`Burst Lightning`**: unkicked (2 damage) vs kicked `{4}` (4 damage).
- **`Cyclonic Rift`**: normal target vs Overload `{6}{U}` bouncing every nonland
  permanent opponents control (including hexproof) while keeping lands and your board.
- **`Brain Freeze`**, **`Empty the Warrens`**, **`Flusterstorm`**: Storm copying for
  prior spells cast this turn.
- **`Pick Your Poison`** & **`Sheoldred's Edict`**: modal opponent sacrifices across
  artifacts, enchantments, flyers, nontoken creatures, creature tokens, and planeswalkers.
- **`Subterranean Tremors`**: X thresholds (non-flying damage, X ≥ 4 artifact wipe,
  X ≥ 8 creating an 8/8 Lizard token).
- **`Awaken the Woods`**: creating X 1/1 green Forest Dryad land creature tokens.
- **`Armageddon`**, **`Crop Rotation`**, **`Culling the Weak`**, **`Deduce`**,
  **`Duty Beyond Death`**, **`Helping Hand`**, **`Hop to It`**, **`Locust Spray`**,
  **`Preordain`**, **`Pyretic Ritual`**, **`Repel Calamity`**, **`Requisition Raid`**,
  **`Shared Roots`**, **`Sleight of Hand`**, **`Stock Up`**, and **`Zombify`**.
-/

namespace Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def soaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ### `Royal Treatment` (hexproof + Royal Role `+1/+1` & `ward {1}` + CR 704.5z Role SBA) -/

#guard
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand (addToHand soaCardMain royalTreatment ⟨0⟩) monstrousRage ⟨0⟩) lightningBolt ⟨1⟩)
    ⟨0⟩ 1) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨1⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let rt := handCardNamed g0 ⟨0⟩ "Royal Treatment"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ rt.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let royalRoleOk :=
    onBattlefield g1 "Royal" &&
    g1.power bear1 == 3 && g1.toughness bear1 == 3 &&
    g1.hasKeyword bear1 (fun | .hexproof none => true | _ => false) &&
    g1.hasKeyword bear1 (fun | .ward _ => true | _ => false)
  -- Same turn: hexproof prevents opponent's Lightning Bolt from targeting Bear
  let g1p := mustApply g1 ⟨0⟩ .pass
  let bolt1 := handCardNamed g1p ⟨1⟩ "Lightning Bolt"
  let hexproofBlocksThisTurn :=
    !(g1p.apply ⟨1⟩ (.cast bolt1.id) >>= (·.apply ⟨1⟩ (.target (.permanent bear1.id)))).isOk
  -- Next turn: hexproof wore off, but Royal Role's ward {1} counters opponent's Bolt if unpaid!
  let gNext := withRedMana (advanceToPlayerMain g1 ⟨1⟩) ⟨1⟩ 1
  let bearN := namedPermanent gNext "Grizzly Bears"
  let boltN := handCardNamed gNext ⟨1⟩ "Lightning Bolt"
  let gWard := Idle.settle (mustApply (proposeTargeted gNext ⟨1⟩ boltN.id (.permanent bearN.id)) ⟨1⟩ .pay) 40
  let wardCounteredBolt := onBattlefield gWard "Grizzly Bears" && inGraveyard gWard ⟨1⟩ "Lightning Bolt"
  -- CR 704.5z: Attaching a Monster Role (`Monstrous Rage`) under the same controller replaces Royal Role!
  let gMR := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ (handCardNamed g1 ⟨0⟩ "Monstrous Rage").id
    (.permanent bear1.id)) ⟨0⟩ .pay) 30
  let roleSbaReplaced :=
    onBattlefield gMR "Monster" && !onBattlefield gMR "Royal" &&
    gMR.hasSimpleKeyword (namedPermanent gMR "Grizzly Bears") .trample
  royalRoleOk && hexproofBlocksThisTurn && wardCounteredBolt && roleSbaReplaced

/-! ### `Brotherhood's End` & `Burst Lightning` -/

#guard
  let pwCard : CardDef :=
    fromOracle ["Test Walker", "{2}{R}", "Legendary Planeswalker — Chandra", "3",
      "+1: You gain 1 life."]
  let art2 : CardDef := fromOracle ["Cheap Relic", "{2}", "Artifact"]
  let art4 : CardDef := fromOracle ["Big Relic", "{4}", "Artifact"]
  -- Mode 0: 3 damage to each creature and each planeswalker
  let g0 := enterPermanent (addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand soaCardMain brotherhoodsEnd ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩) art2 ⟨1⟩ ⟨1⟩) pwCard ⟨1⟩
  let be0 := handCardNamed g0 ⟨0⟩ "Brotherhood's End"
  let gM0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast be0.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 30
  let mode0Ok := !onBattlefield gM0 "Grizzly Bears" && !onBattlefield gM0 "Test Walker" &&
    onBattlefield gM0 "Rumbling Baloth" && (namedPermanent gM0 "Rumbling Baloth").status.damage == 3 &&
    onBattlefield gM0 "Cheap Relic"
  -- Mode 1: destroy all artifacts with MV 3 or less (Big Relic MV 4 survives)
  let g1 := addPermanent (addPermanent (withRedMana (addToHand soaCardMain brotherhoodsEnd ⟨0⟩) ⟨0⟩ 3)
    art2 ⟨1⟩ ⟨1⟩) art4 ⟨1⟩ ⟨1⟩
  let be1 := handCardNamed g1 ⟨0⟩ "Brotherhood's End"
  let gM1 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast be1.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 30
  let mode1Ok := !onBattlefield gM1 "Cheap Relic" && onBattlefield gM1 "Big Relic"
  -- Burst Lightning: unkicked = 2 dmg, kicked = 4 dmg
  let gU := withRedMana (addToHand soaCardMain burstLightning ⟨0⟩) ⟨0⟩ 1
  let blU := handCardNamed gU ⟨0⟩ "Burst Lightning"
  let gU1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gU ⟨0⟩ (.cast blU.id))
    ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let gK := withRedMana (addToHand soaCardMain burstLightning ⟨0⟩) ⟨0⟩ 5
  let blK := handCardNamed gK ⟨0⟩ "Burst Lightning"
  let gK1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gK ⟨0⟩ (.cast blK.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  mode0Ok && mode1Ok && (gU1.player ⟨1⟩).life == 18 && (gK1.player ⟨1⟩).life == 16

/-! ### `Cyclonic Rift` (Normal & Overload) -/

#guard
  let hexBear : CardDef := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withBlueMana (addToHand soaCardMain cyclonicRift ⟨0⟩) ⟨0⟩ 7)
    hexBear ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Cyclonic Rift"
  let gOver := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  !onBattlefield gOver "Hex Bear" && !onBattlefield gOver "Hill Giant" &&
    inHand gOver ⟨1⟩ "Hex Bear" && inHand gOver ⟨1⟩ "Hill Giant" &&
    onBattlefield gOver "Mountain" && onBattlefield gOver "Grizzly Bears"

/-! ### Storm: `Brain Freeze`, `Empty the Warrens`, `Flusterstorm` -/

#guard
  -- Cast 2 prior spells (`Pyretic Ritual` + `Shock`), then `Empty the Warrens` (3 copies = 6 Goblins!)
  let g0 := withRedMana (addToHand (addToHand (addToHand soaCardMain pyreticRitual ⟨0⟩)
    shock ⟨0⟩) emptyTheWarrens ⟨0⟩) ⟨0⟩ 5
  let pr := handCardNamed g0 ⟨0⟩ "Pyretic Ritual"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pr.id)) ⟨0⟩ .pay) 20
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let etw := handCardNamed g2 ⟨0⟩ "Empty the Warrens"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast etw.id)) ⟨0⟩ .pay) 40
  let warrensOk := creaturesNamed g3 "Goblin" == 6
  -- Brain Freeze after 1 prior spell -> 2 copies milling 6 cards total
  let gB0 := withBlueMana (withRedMana (addToHand (addToHand soaCardMain shock ⟨0⟩) brainFreeze ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let shB := handCardNamed gB0 ⟨0⟩ "Shock"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ shB.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let bf := handCardNamed gB1 ⟨0⟩ "Brain Freeze"
  let oppLib0 := (gB1.player ⟨1⟩).library.size
  let gB2 := Idle.settle (mustApply (proposeTargeted gB1 ⟨0⟩ bf.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let brainFreezeOk := (gB2.player ⟨1⟩).library.size + 6 == oppLib0
  -- Flusterstorm countering Shock with Storm copies
  let gF0 := withRedMana (withBlueMana (addToHand (addToHand soaCardMain shock ⟨0⟩) flusterstorm ⟨1⟩) ⟨1⟩ 1) ⟨0⟩ 2
  let shF := handCardNamed gF0 ⟨0⟩ "Shock"
  let gF1 := mustApply (mustApply (proposeTargeted gF0 ⟨0⟩ shF.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shFStack := gF1.stack[0]!.objectId
  let fs := handCardNamed gF1 ⟨1⟩ "Flusterstorm"
  let gF2 := Idle.settle (mustApply (proposeTargeted gF1 ⟨1⟩ fs.id (.card shFStack)) ⟨1⟩ .pay) 40
  let flusterOk := inGraveyard gF2 ⟨0⟩ "Shock" && (gF2.player ⟨1⟩).life == 20
  warrensOk && brainFreezeOk && flusterOk

/-! ### `Pick Your Poison` & `Sheoldred's Edict` -/

#guard
  let flyer : CardDef := fromOracle ["Test Bird", "{1}{U}", "Creature — Bird", "1/1", "Flying"]
  let gP0 := addPermanent (addPermanent (withGreenMana (addToHand soaCardMain pickYourPoison ⟨0⟩) ⟨0⟩ 1)
    grizzlyBears ⟨1⟩ ⟨1⟩) flyer ⟨1⟩ ⟨1⟩
  let pyp := handCardNamed gP0 ⟨0⟩ "Pick Your Poison"
  let gP1 := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast pyp.id)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ .pay) 30
  let pypOk := !onBattlefield gP1 "Test Bird" && onBattlefield gP1 "Grizzly Bears"
  -- Sheoldred's Edict mode 1 (creature token) leaves nontoken creature intact
  let tok : CardDef := { grizzlyBears with name := "Token Bear", isToken := true }
  let gE0 := addPermanent (addPermanent (withBlackMana (addToHand soaCardMain sheoldredsEdict ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) tok ⟨1⟩ ⟨1⟩
  let se := handCardNamed gE0 ⟨0⟩ "Sheoldred's Edict"
  let gE1 := Idle.settle (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast se.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 30
  let edictOk := !onBattlefield gE1 "Token Bear" && onBattlefield gE1 "Grizzly Bears"
  pypOk && edictOk

/-! ### `Subterranean Tremors` & `Awaken the Woods` -/

#guard
  let flyer : CardDef := fromOracle ["Sky Bird", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
  let relic : CardDef := fromOracle ["Relic Box", "{2}", "Artifact"]
  let gT0 := addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand soaCardMain subterraneanTremors ⟨0⟩) ⟨0⟩ 9)
    grizzlyBears ⟨1⟩ ⟨1⟩) flyer ⟨1⟩ ⟨1⟩) relic ⟨1⟩ ⟨1⟩
  let st := handCardNamed gT0 ⟨0⟩ "Subterranean Tremors"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast st.id)) ⟨0⟩ (.chooseX 8)) ⟨0⟩ .pay) 30
  let tremorsOk :=
    !onBattlefield gT1 "Grizzly Bears" && onBattlefield gT1 "Sky Bird" &&
    !onBattlefield gT1 "Relic Box" && onBattlefield gT1 "Lizard" &&
    gT1.power (namedPermanent gT1 "Lizard") == 8
  -- Awaken the Woods (X = 3) creates three 1/1 green Forest Dryad land creature tokens
  let gA0 := withGreenMana (addToHand soaCardMain awakenTheWoods ⟨0⟩) ⟨0⟩ 5
  let atw := handCardNamed gA0 ⟨0⟩ "Awaken the Woods"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast atw.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 30
  let dryads := gA1.battlefield.filter (·.name == "Forest Dryad")
  let awakenOk := dryads.size == 3 && dryads.all (fun o => gA1.isLand o && gA1.isCreature o && gA1.power o == 1)
  tremorsOk && awakenOk

/-! ### Utility SOA cards: `Armageddon`, `Crop Rotation`, `Culling the Weak`, `Deduce`, `Duty Beyond Death`, `Helping Hand`, `Hop to It`, `Preordain`, `Repel Calamity`, `Requisition Raid`, `Shared Roots`, `Sleight of Hand`, `Stock Up`, `Zombify` -/

#guard
  -- Armageddon destroys all lands
  let gArm := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain armageddon ⟨0⟩) ⟨0⟩ 4)
    plains ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let gArm1 := Idle.settle (mustApply (mustApply gArm ⟨0⟩ (.cast (handCardNamed gArm ⟨0⟩ "Armageddon").id)) ⟨0⟩ .pay) 20
  let armOk := !onBattlefield gArm1 "Plains" && !onBattlefield gArm1 "Mountain"
  -- Culling the Weak sacrifices a creature as additional cost and adds {B}{B}{B}{B}
  let gCW := addPermanent (withBlackMana (addToHand soaCardMain cullingTheWeak ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearCW := namedPermanent gCW "Grizzly Bears"
  let gCW1 := mustApply (mustApply gCW ⟨0⟩ (.cast (handCardNamed gCW ⟨0⟩ "Culling the Weak").id)) ⟨0⟩ .pay
  let gCW1 := match gCW1.pending with
    | .resolutionChoice p _ =>
      match gCW1.apply p (.sacrifice bearCW.id) with
      | .ok g' => g'
      | .error _ => mustApply gCW1 p (.choosePermanents #[bearCW.id])
    | _ => gCW1
  let gCW2 := Idle.settle gCW1 20
  let cwOk := !onBattlefield gCW2 "Grizzly Bears" && (gCW2.player ⟨0⟩).manaPool.total == 4
  -- Deduce draws 1 card and creates a Clue token
  let gDed := withBlueMana (addToHand soaCardMain deduce ⟨0⟩) ⟨0⟩ 2
  let gDed1 := Idle.settle (mustApply (mustApply gDed ⟨0⟩ (.cast (handCardNamed gDed ⟨0⟩ "Deduce").id)) ⟨0⟩ .pay) 20
  let dedOk := handSize gDed1 ⟨0⟩ == 1 && onBattlefield gDed1 "Clue"
  -- Hop to It creates three 1/1 white Rabbit tokens
  let gHop := withWhiteMana (addToHand soaCardMain hopToIt ⟨0⟩) ⟨0⟩ 3
  let gHop1 := Idle.settle (mustApply (mustApply gHop ⟨0⟩ (.cast (handCardNamed gHop ⟨0⟩ "Hop to It").id)) ⟨0⟩ .pay) 20
  let hopOk := creaturesNamed gHop1 "Rabbit" == 3
  -- Helping Hand returns MV ≤ 3 creature tapped; Zombify returns any creature untapped
  let gHH := addToGraveyard (withWhiteMana (addToHand soaCardMain helpingHand ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩
  let hhCard := handCardNamed gHH ⟨0⟩ "Helping Hand"
  let bearGy := namedGraveyardCard gHH ⟨0⟩ "Grizzly Bears"
  let gHH1 := Idle.settle (mustApply (proposeTargeted gHH ⟨0⟩ hhCard.id (.card bearGy.id)) ⟨0⟩ .pay) 20
  let hhOk := onBattlefield gHH1 "Grizzly Bears" && (namedPermanent gHH1 "Grizzly Bears").status.tapped
  let gZom := addToGraveyard (withBlackMana (addToHand soaCardMain zombify ⟨0⟩) ⟨0⟩ 4) rumblingBaloth ⟨0⟩
  let zomCard := handCardNamed gZom ⟨0⟩ "Zombify"
  let balGy := namedGraveyardCard gZom ⟨0⟩ "Rumbling Baloth"
  let gZom1 := Idle.settle (mustApply (proposeTargeted gZom ⟨0⟩ zomCard.id (.card balGy.id)) ⟨0⟩ .pay) 20
  let zomOk := onBattlefield gZom1 "Rumbling Baloth" && !(namedPermanent gZom1 "Rumbling Baloth").status.tapped
  -- Repel Calamity destroys creature with power/toughness ≥ 4 (rejects 2/2 Bear)
  let gRC := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain repelCalamity ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let rcCard := handCardNamed gRC ⟨0⟩ "Repel Calamity"
  let rcRejectsBear :=
    !(gRC.apply ⟨0⟩ (.cast rcCard.id) >>= (·.apply ⟨0⟩ (.target (.permanent (namedPermanent gRC "Grizzly Bears").id)))).isOk
  let gRC1 := Idle.settle (mustApply (proposeTargeted gRC ⟨0⟩ rcCard.id
    (.permanent (namedPermanent gRC "Rumbling Baloth").id)) ⟨0⟩ .pay) 20
  let rcOk := rcRejectsBear && !onBattlefield gRC1 "Rumbling Baloth" && onBattlefield gRC1 "Grizzly Bears"
  -- Requisition Raid Spree: modes 0 (destroy artifact) + 2 (+1/+1 counter on each creature target player controls)
  let relicR : CardDef := fromOracle ["Raid Relic", "{1}", "Artifact"]
  let gRR := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain requisitionRaid ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) relicR ⟨1⟩ ⟨1⟩
  let rrCard := handCardNamed gRR ⟨0⟩ "Requisition Raid"
  let gRR1 := mustApply (mustApply (mustApply gRR ⟨0⟩ (.cast rrCard.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let gRR1 := if gRR1.pending == .chooseMode ⟨0⟩ then mustApply gRR1 ⟨0⟩ .decline else gRR1
  let gRR2 := Idle.settle (mustApply (mustApply (mustApply gRR1 ⟨0⟩
    (.target (.permanent (namedPermanent gRR1 "Raid Relic").id))) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 30
  let rrOk := !onBattlefield gRR2 "Raid Relic" && counters gRR2 "Grizzly Bears" == 1
  -- Stock Up looks at top 5, puts 2 into hand and 3 on bottom
  let gSU := withBlueMana (addToHand soaCardMain stockUp ⟨0⟩) ⟨0⟩ 3
  let gSU1 := passBoth (mustApply (mustApply gSU ⟨0⟩ (.cast (handCardNamed gSU ⟨0⟩ "Stock Up").id)) ⟨0⟩ .pay)
  let gSU2 := match gSU1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSU1 p (.choosePermanents (spec.candidates.extract 0 2))) 30
    | _ => Idle.settle gSU1 30
  let suOk := handSize gSU2 ⟨0⟩ == 2
  -- Shared Roots puts basic land onto battlefield tapped
  let gSR := addToLibraryTop (emptyLibrary (withGreenMana (addToHand soaCardMain sharedRoots ⟨0⟩) ⟨0⟩ 2) ⟨0⟩) forest ⟨0⟩
  let gSR1 := passBoth (mustApply (mustApply gSR ⟨0⟩ (.cast (handCardNamed gSR ⟨0⟩ "Shared Roots").id)) ⟨0⟩ .pay)
  let gSR2 := match gSR1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSR1 p (.choosePermanents #[spec.candidates[0]!])) 20
    | _ => Idle.settle gSR1 20
  let srOk := onBattlefield gSR2 "Forest" && (namedPermanent gSR2 "Forest").status.tapped
  -- Preordain & Sleight of Hand
  let gPr := withBlueMana (addToHand soaCardMain preordain ⟨0⟩) ⟨0⟩ 1
  let gPr1 := passBoth (mustApply (mustApply gPr ⟨0⟩ (.cast (handCardNamed gPr ⟨0⟩ "Preordain").id)) ⟨0⟩ .pay)
  let gPr2 := Idle.settle (keepScry gPr1) 20
  let prOk := handSize gPr2 ⟨0⟩ == 1
  let gSoH := withBlueMana (addToHand soaCardMain sleightOfHand ⟨0⟩) ⟨0⟩ 1
  let gSoH1 := passBoth (mustApply (mustApply gSoH ⟨0⟩ (.cast (handCardNamed gSoH ⟨0⟩ "Sleight of Hand").id)) ⟨0⟩ .pay)
  let gSoH2 := match gSoH1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSoH1 p (.choosePermanents #[spec.candidates[0]!])) 20
    | _ => Idle.settle gSoH1 20
  let sohOk := handSize gSoH2 ⟨0⟩ == 1
  armOk && cwOk && dedOk && hopOk && hhOk && zomOk && rcOk && rrOk && suOk && srOk && prOk && sohOk

end Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive
end

/-! ## Consolidated from `TeenageMutantNinjaTurtles.lean` -/

section
/-!
# Teenage Mutant Ninja Turtles (TMT) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature TMT cards and engine
extensions:
- `Karai, Future of the Foot`: `CastContextPred.sneakPaid` (`thisTurn := true`)
  returns creature from graveyard to battlefield on the sneak turn, and to hand
  on subsequent turns.
- `Raph & Leo, Sibling Rivals`: `Condition.isFirstCombatPhaseOfTurn` untaps
  attackers and grants an additional combat phase on the first combat of the
  turn, but does not trigger again during the extra combat phase.
- `Turtle Van`: `CostKind.crew` + `ObjectHistoryPred.crewedThisTurn` tracks
  which creatures crewed the Vehicle this turn, puts a `+1/+1` counter on one,
  and doubles `+1/+1` counters only on Mutants, Ninjas, or Turtles.
- `Rat King, Verminister`: Disappear Rat token + `+1/+1` counter, and
  sacrificing three Rats to return target creature card and all other cards
  with the same name from your graveyard to the battlefield tapped.
- `Broadcast Takeover`: gains control of all opponent artifacts until end of
  turn, untaps them, and grants haste.
- `Raphael, Ninja Destroyer` + `Agent.choose`: `StaticCombatRule.mustBeBlockedIfAble`
  (CR 509.1c) enforcement and AI blocker selection.
- `Wingnut, Bat on the Belfry`: Alliance choice of flying/menace/haste until
  end of turn and attack pump to other attacking creatures.
- `Mikey & Leo, Chaos & Order`: once-each-turn draw on putting a counter.
- `Dark Leo & Shredder`: attacking Ninjas have deathtouch; combat damage
  creates a Ninja token and halves opponent's life (rounded up) at 5+ Ninjas.
- `Renet, Temporal Apprentice`: bounces only other nonland permanents that
  entered this turn.
- `Stomped by the Foot` (sacrifice kicker) and `Saved by the Shell` (Turtle
  cost reduction).
- `Northampton Farm`: exiling owned creatures and returning one to battlefield
  and the rest to hand.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtles

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerPrecombatMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ### `Karai, Future of the Foot` (sneakPaid thisTurn -> battlefield vs. later turn -> hand) -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addPermanent
    (addToHand tmtCardMain karaiFutureOfTheFoot ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) crawWurm ⟨0⟩
  -- Turn 1 combat: attack unblocked with Bears, cast Karai via Sneak {2}{W}{B}!
  let gC := passBoth (skipTo g0 .beginningOfCombat 80)
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[(namedPermanent gC "Grizzly Bears").id])
  let gDB := everyColor (mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let karai := handCardNamed gDB ⟨0⟩ "Karai, Future of the Foot"
  let bears := namedPermanent gDB "Grizzly Bears"
  let gSnk := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak karai.id bears.id)) ⟨0⟩ .pay) 40
  -- Advance past combat damage: Karai's trigger targets Hill Giant -> returns to BATTLEFIELD because sneak paid THIS turn!
  let gDmg := passBoth gSnk
  let hgGy := namedGraveyardCard gDmg ⟨0⟩ "Hill Giant"
  let gTgt1 := match gDmg.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDmg ⟨0⟩ (.target (.card hgGy.id))) 40
    | _ => Idle.settle gDmg 40
  let sneakTurnReturnedToBf := onBattlefield gTgt1 "Hill Giant"
  -- Advance to player 0's NEXT turn and attack unblocked with Karai:
  -- sneak cost was NOT paid THIS turn -> returns Craw Wurm to HAND instead!
  let gNext := advanceToPlayerPrecombatMain gTgt1 ⟨0⟩
  let gC2 := passBoth (skipTo gNext .beginningOfCombat 80)
  let gAtt2 := mustApply gC2 ⟨0⟩ (.declareAttackers #[(namedPermanent gC2 "Karai, Future of the Foot").id])
  let gDB2 := mustApply (skipToPending gAtt2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDmg2 := passBoth gDB2
  let cwGy := namedGraveyardCard gDmg2 ⟨0⟩ "Craw Wurm"
  let gTgt2 := match gDmg2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDmg2 ⟨0⟩ (.target (.card cwGy.id))) 40
    | _ => Idle.settle gDmg2 40
  let laterTurnReturnedToHand := inHand gTgt2 ⟨0⟩ "Craw Wurm" && !onBattlefield gTgt2 "Craw Wurm"
  sneakTurnReturnedToBf && laterTurnReturnedToHand

/-! ### `Raph & Leo, Sibling Rivals` (extra combat ONLY on first combat phase of turn) -/

#guard
  let g0 := addPermanent tmtCardMain raphAndLeoSiblingRivals ⟨0⟩ ⟨0⟩
  let gC1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let rl := namedPermanent gC1 "Raph & Leo, Sibling Rivals"
  let gAtt1 := mustApply gC1 ⟨0⟩ (.declareAttackers #[rl.id])
  let gTgt1 := match gAtt1.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gAtt1 ⟨0⟩ (.target (.permanent rl.id))) 40
    | _ => Idle.settle gAtt1 40
  let extraScheduled1 := gTgt1.additionalCombatPhases == 1 && !(namedPermanent gTgt1 "Raph & Leo, Sibling Rivals").status.tapped
  let gDB1 := mustApply (skipToPending gTgt1 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Second combat phase: attack again -> isFirstCombatPhaseOfTurn is FALSE, so NO third combat phase!
  let gC2 := passBoth (skipTo gDB1 .beginningOfCombat 80)
  let gAtt2 := Idle.settle (mustApply gC2 ⟨0⟩ (.declareAttackers #[rl.id])) 40
  let noThirdCombat := gAtt2.additionalCombatPhases == 0
  let gDB2 := mustApply (skipToPending gAtt2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB2 .postcombatMain 80) 40
  -- Dealt 2 damage in combat 1 + 2 damage in combat 2 = 4 total (opp life 20 -> 16)
  extraScheduled1 && noThirdCombat && life gPost ⟨1⟩ == 16

/-! ### `Turtle Van` (Crew 1 + crewedThisTurn + Mutant/Ninja/Turtle counter doubling) -/

#guard
  -- Case 1: Leonardo, Cutting Edge (Turtle, already has 1 +1/+1 counter) crews Turtle Van ->
  -- Turtle Van attacks -> puts +1/+1 counter (2) -> doubles because Turtle (4)!
  let g0 := addPermanent (addPermanent tmtCardMain turtleVan ⟨0⟩ ⟨0⟩) leonardoCuttingEdge ⟨0⟩ ⟨0⟩
  let leo := namedPermanent g0 "Leonardo, Cutting Edge"
  let g1 := g0.recordPutCounters leo.id .plusOnePlusOne 1
  let van := namedPermanent g1 "Turtle Van"
  let gCrew := mustApply (mustApply g1 ⟨0⟩ (.activate van.id 0)) ⟨0⟩ (.choosePermanents #[leo.id])
  let gCrewed := Idle.settle gCrew 40
  let gAtt := passBoth (skipTo gCrewed .beginningOfCombat 80)
  let gDecl := mustApply gAtt ⟨0⟩ (.declareAttackers #[van.id])
  let gRes := match gDecl.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gDecl ⟨0⟩ (.target (.permanent leo.id))) 40
    | _ => Idle.settle gDecl 40
  let turtleDoubled := counters gRes "Leonardo, Cutting Edge" == 4
  -- Case 2: Grizzly Bears (not Mutant/Ninja/Turtle) crews Turtle Van -> puts 1 counter, NO doubling (1)!
  let gB0 := addPermanent (addPermanent tmtCardMain turtleVan ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent gB0 "Grizzly Bears"
  let vanB := namedPermanent gB0 "Turtle Van"
  let gBCrewed := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.activate vanB.id 0)) ⟨0⟩ (.choosePermanents #[bears.id])) 40
  let gBAtt := passBoth (skipTo gBCrewed .beginningOfCombat 80)
  let gBDecl := mustApply gBAtt ⟨0⟩ (.declareAttackers #[vanB.id])
  let gBRes := match gBDecl.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gBDecl ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle gBDecl 40
  let bearNotDoubled := counters gBRes "Grizzly Bears" == 1
  turtleDoubled && bearNotDoubled

/-! ### `Rat King, Verminister` (sacrifice 3 Rats -> return target creature + all same-name cards tapped) -/

#guard
  let ratToken : CardDef := fromOracle ["Rat", "", "Creature — Rat", "1/1"]
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent (addPermanent (addPermanent
    tmtCardMain ratKingVerminister ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩) ratToken ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let rk := namedPermanent g0 "Rat King, Verminister"
  let bear1 := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let rats := (g0.permanentsOf ⟨0⟩).filter (·.name == "Rat")
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate rk.id 0)) ⟨0⟩ (.target (.card bear1.id))
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (rats.map (·.id)))
  let g3 := Idle.settle g2 40
  let bearsOnBf := g3.battlefield.filter (·.name == "Grizzly Bears")
  bearsOnBf.size == 2 && bearsOnBf.all (·.status.tapped) && (g3.permanentsOf ⟨0⟩ |>.filter (·.name == "Rat")).isEmpty

/-! ### `Broadcast Takeover` (gain control of all opponent artifacts until EOT, untap, haste) -/

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtCardMain broadcastTakeover ⟨0⟩) ⟨0⟩ 6)
    omniCheesePizza ⟨1⟩ ⟨1⟩) buzzBots ⟨1⟩ ⟨1⟩
  let g1 := tapped (tapped g0 "Omni-Cheese Pizza") "Buzz Bots"
  let bt := handCardNamed g1 ⟨0⟩ "Broadcast Takeover"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bt.id)) ⟨0⟩ .pay) 40
  let pizza := namedPermanent g2 "Omni-Cheese Pizza"
  let bots := namedPermanent g2 "Buzz Bots"
  g2.controllerOf pizza == some ⟨0⟩ && !pizza.status.tapped &&
    g2.controllerOf bots == some ⟨0⟩ && !bots.status.tapped && g2.hasHaste bots

/-! ### `Raphael, Ninja Destroyer` + `Agent.choose` (`mustBeBlockedIfAble` CR 509.1c) -/

#guard
  -- Case 1: Untapped able blocker -> Agent.choose chooses to block Raphael legally!
  let g0 := addPermanent (addPermanent tmtCardMain raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let raph := namedPermanent g1 "Raphael, Ninja Destroyer"
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers #[raph.id])) .declareBlockers 80
  let (aiLegal, aiBlocksRaph) :=
    match Agent.choose g2 ⟨1⟩ with
    | none => (false, false)
    | some aiAct =>
      match g2.apply ⟨1⟩ aiAct with
      | .ok g3 => (true, !(g3.blockersOf raph.id).isEmpty)
      | .error _ => (false, false)
  -- Case 2: Blocker is tapped -> unable to block, so declaring no blockers is legal!
  let gT0 := tapped (addPermanent (addPermanent tmtCardMain raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) "Grizzly Bears"
  let gT1 := passBoth (skipTo gT0 .beginningOfCombat 80)
  let raphT := namedPermanent gT1 "Raphael, Ninja Destroyer"
  let gT2 := skipToPending (mustApply gT1 ⟨0⟩ (.declareAttackers #[raphT.id])) .declareBlockers 80
  let tappedNoBlockOk := (gT2.apply ⟨1⟩ (.declareBlockers #[])).isOk
  aiLegal && aiBlocksRaph && tappedNoBlockOk

/-! ### `Wingnut, Bat on the Belfry` (Alliance keyword choice + attack pump to other attackers) -/

#guard
  let g0 := addPermanent (everyColor (addToHand tmtCardMain squirrelanoids ⟨0⟩) ⟨0⟩ 4)
    wingnutBatOnTheBelfry ⟨0⟩ ⟨0⟩
  let sq := handCardNamed g0 ⟨0⟩ "Squirrelanoids"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay))
  -- Choose mode 0 (flying) from Wingnut's Alliance choice
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  let wn := namedPermanent g2 "Wingnut, Bat on the Belfry"
  let sqBf := namedPermanent g2 "Squirrelanoids"
  let hasFly := g2.hasKeyword wn (· == Keyword.flying)
  -- Give Squirrelanoids haste so both attack; Wingnut's attack trigger pumps Squirrelanoids (+1/+0 -> 2/1)!
  let g3 := g2.createEffect (.keywordsUntilEot sqBf.id #[Keyword.haste])
  let gC := passBoth (skipTo g3 .beginningOfCombat 80)
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[wn.id, sqBf.id])) 40
  hasFly && gAtt.power (namedPermanent gAtt "Squirrelanoids") == 2 &&
    gAtt.power (namedPermanent gAtt "Wingnut, Bat on the Belfry") == 1

/-! ### `Mikey & Leo, Chaos & Order` (once-each-turn counter draw) -/

#guard
  let putCounter : CardDef := fromOracle ["Test Counter Spell", "{G}", "Instant",
    "Put a +1/+1 counter on target creature."]
  let g0 := addPermanent (withGreenMana (addToHand (addToHand tmtCardMain putCounter ⟨0⟩) putCounter ⟨0⟩) ⟨0⟩ 4)
    mikeyAndLeoChaosAndOrder ⟨0⟩ ⟨0⟩
  let ml := namedPermanent g0 "Mikey & Leo, Chaos & Order"
  let c1 := handCardNamed g0 ⟨0⟩ "Test Counter Spell"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ c1.id (.permanent ml.id)) ⟨0⟩ .pay) 40
  let handAfterFirst := handSize g1 ⟨0⟩  -- 1 spell left + 1 drawn = 2
  let c2 := handCardNamed g1 ⟨0⟩ "Test Counter Spell"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ c2.id (.permanent ml.id)) ⟨0⟩ .pay) 40
  let handAfterSecond := handSize g2 ⟨0⟩  -- 0 spells left + 0 drawn = 1 (did NOT trigger a second time!)
  handAfterFirst == 2 && handAfterSecond == 1 && counters g2 "Mikey & Leo, Chaos & Order" == 2

/-! ### `Dark Leo & Shredder` (attacking Ninjas deathtouch + 5+ Ninjas half-life loss) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    tmtCardMain darkLeoAndShredder ⟨0⟩ ⟨0⟩)
    leonardoCuttingEdge ⟨0⟩ ⟨0⟩) donatelloGadgetMaster ⟨0⟩ ⟨0⟩) shredderUnrelenting ⟨0⟩ ⟨0⟩
  -- 4 Ninjas on battlefield; Dark Leo & Shredder (1/3) attacks -> has deathtouch, deals 1 damage (20 -> 19),
  -- creates 5th Ninja token -> 5 Ninjas controlled -> opponent loses half of 19 rounded up (10) -> life = 9!
  let gC := passBoth (skipTo g0 .beginningOfCombat 80)
  let dls := namedPermanent gC "Dark Leo & Shredder"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[dls.id])
  let hasDtAttacking := gAtt.hasKeyword (namedPermanent gAtt "Dark Leo & Shredder") (· == Keyword.deathtouch)
  let gDB := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB .postcombatMain 80) 40
  hasDtAttacking && onBattlefield gPost "Ninja" && life gPost ⟨1⟩ == 9

/-! ### `Renet, Temporal Apprentice` (bounces only other nonland permanents that entered this turn) -/

#guard
  -- Pre-existing permanent (`Hill Giant` from start) + permanent cast THIS turn (`Grizzly Bears`) + land played THIS turn (`Forest`)
  let g0 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtCardMain
    grizzlyBears ⟨0⟩) forest ⟨0⟩) renetTemporalApprentice ⟨0⟩) ⟨0⟩ 10) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ (.playLand (handCardNamed g0 ⟨0⟩ "Forest").id)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Grizzly Bears").id)) ⟨0⟩ .pay) 40
  -- Advance to next turn? No, Hill Giant was added via addPermanent without an enters event this turn!
  -- Cast Renet -> bounces Grizzly Bears (entered this turn), keeps Hill Giant (didn't enter this turn), Forest (land), and Renet (other)!
  let renet := handCardNamed g2 ⟨0⟩ "Renet, Temporal Apprentice"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast renet.id)) ⟨0⟩ .pay) 40
  onBattlefield g3 "Renet, Temporal Apprentice" &&
    onBattlefield g3 "Hill Giant" &&
    onBattlefield g3 "Forest" &&
    !onBattlefield g3 "Grizzly Bears" && inHand g3 ⟨0⟩ "Grizzly Bears"

/-! ### `Stomped by the Foot` (sacrifice kicker) & `Saved by the Shell` (Turtle cost reduction) -/

#guard
  -- Stomped by the Foot kicked (sacrificing Skateboard) kills a 5/5 (`Foot Ninjas`)!
  let g0 := addPermanent (addPermanent (withBlackMana (addToHand tmtCardMain stompedByTheFoot ⟨0⟩) ⟨0⟩ 4)
    skateboard ⟨0⟩ ⟨0⟩) footNinjas ⟨1⟩ ⟨1⟩
  let sbf := handCardNamed g0 ⟨0⟩ "Stomped by the Foot"
  let fn := namedPermanent g0 "Foot Ninjas"
  let sb := namedPermanent g0 "Skateboard"
  let g1 := mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sbf.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.permanent fn.id))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[sb.id])
  let g2 := Idle.settle g1 40
  let kickedKilled := !onBattlefield g2 "Foot Ninjas" && !onBattlefield g2 "Skateboard"
  -- Saved by the Shell ({1}{G}) cast for just {G} when controlling a Turtle (`Leonardo, Cutting Edge`)!
  let gS0 := addPermanent (withGreenMana (addToHand tmtCardMain savedByTheShell ⟨0⟩) ⟨0⟩ 1)
    leonardoCuttingEdge ⟨0⟩ ⟨0⟩
  let sbs := handCardNamed gS0 ⟨0⟩ "Saved by the Shell"
  let leo := namedPermanent gS0 "Leonardo, Cutting Edge"
  let gS1 := Idle.settle (mustApply (proposeTargeted gS0 ⟨0⟩ sbs.id (.permanent leo.id)) ⟨0⟩ .pay) 40
  let leoAfter := namedPermanent gS1 "Leonardo, Cutting Edge"
  let shellOk := counters gS1 "Leonardo, Cutting Edge" == 1 &&
    gS1.hasKeyword leoAfter (· == Keyword.trample) &&
    gS1.hasKeyword leoAfter (· == Keyword.indestructible)
  kickedKilled && shellOk

/-! ### `Northampton Farm` (exile owned creatures; sacrifice returns 1 to battlefield & others to hand) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor tmtCardMain ⟨0⟩ 8)
    northamptonFarm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let farm := namedPermanent g0 "Northampton Farm"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Exile Bears (ability 1), untap Farm, exile Giant (ability 1), untap Farm, sacrifice Farm (ability 2)!
  let g1 := Idle.settle (activateId g0 farm.id 1 [.target (.permanent bears.id)]) 40
  let g2 := setTapped g1 farm.id false
  let g3 := Idle.settle (activateId g2 farm.id 1 [.target (.permanent giant.id)]) 40
  let g4 := setTapped g3 farm.id false
  let g5 := passBoth (activateId g4 farm.id 2)
  let bearEx := (g5.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[bearEx.id])) 40
  !onBattlefield g6 "Northampton Farm" &&
    onBattlefield g6 "Grizzly Bears" &&
    inHand g6 ⟨0⟩ "Hill Giant"

/-! ### PR Review Regression: CR 509.1c optimal bipartite reassignment (flying/reach + menace) -/

#guard
  -- Scenario 1 (flying + reach bipartite reassignment):
  -- Attacker A (flying, must be blocked), Attacker B (ground, must be blocked);
  -- Blocker X (reach, can block A or B), Blocker Y (ground, can block only B).
  -- Declaring X blocks B (obeying 1 of 2) MUST be rejected; X blocks A + Y blocks B MUST succeed;
  -- Agent.choose MUST pick an optimal declaration obeying both requirements!
  let attA : CardDef := fromOracle ["Must A", "{2}{R}", "Creature — Mutant", "2/2",
    "Flying", "Must A must be blocked if able."]
  let attB : CardDef := fromOracle ["Must B", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B must be blocked if able."]
  let blkX : CardDef := fromOracle ["Reach X", "{1}{G}", "Creature — Spider", "2/4", "Reach"]
  let blkY : CardDef := fromOracle ["Ground Y", "{1}{G}", "Creature — Bear", "2/2"]
  -- Insert B before A on battlefield so a naive battlefield-order greedy loop would pair X -> B first!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent tmtCardMain
    attB ⟨0⟩ ⟨0⟩) attA ⟨0⟩ ⟨0⟩) blkX ⟨1⟩ ⟨1⟩) blkY ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let a := namedPermanent g1 "Must A"
  let b := namedPermanent g1 "Must B"
  let x := namedPermanent g1 "Reach X"
  let y := namedPermanent g1 "Ground Y"
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers #[b.id, a.id])) .declareBlockers 80
  let suboptimalRejected := !(g2.apply ⟨1⟩ (.declareBlockers #[(x.id, b.id)])).isOk
  let optimalAccepted := (g2.apply ⟨1⟩ (.declareBlockers #[(x.id, a.id), (y.id, b.id)])).isOk
  let aiObeysBoth := match Agent.choose g2 ⟨1⟩ with
    | none => false
    | some act =>
      match g2.apply ⟨1⟩ act with
      | .ok g3 => !(g3.blockersOf a.id).isEmpty && !(g3.blockersOf b.id).isEmpty
      | .error _ => false
  -- Scenario 2 (menace vs. two 1-blocker requirements):
  -- Attacker M (menace, must be blocked, needs 2), Attackers B1 & B2 (must be blocked, need 1 each);
  -- Defender has 2 blockers X and Y. Blocking M obeys 1 requirement; blocking B1 and B2 obeys 2!
  let attM : CardDef := fromOracle ["Menace Must", "{2}{R}", "Creature — Mutant", "3/3",
    "Menace", "Menace Must must be blocked if able."]
  let attB1 : CardDef := fromOracle ["Must B1", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B1 must be blocked if able."]
  let attB2 : CardDef := fromOracle ["Must B2", "{2}{R}", "Creature — Mutant", "2/2",
    "Must B2 must be blocked if able."]
  let gM0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent tmtCardMain
    attM ⟨0⟩ ⟨0⟩) attB1 ⟨0⟩ ⟨0⟩) attB2 ⟨0⟩ ⟨0⟩) blkX ⟨1⟩ ⟨1⟩) blkY ⟨1⟩ ⟨1⟩
  let gM1 := passBoth (skipTo gM0 .beginningOfCombat 80)
  let m := namedPermanent gM1 "Menace Must"
  let b1 := namedPermanent gM1 "Must B1"
  let b2 := namedPermanent gM1 "Must B2"
  let xm := namedPermanent gM1 "Reach X"
  let ym := namedPermanent gM1 "Ground Y"
  let gM2 := skipToPending (mustApply gM1 ⟨0⟩ (.declareAttackers #[m.id, b1.id, b2.id])) .declareBlockers 80
  let menaceOnlyRejected := !(gM2.apply ⟨1⟩ (.declareBlockers #[(xm.id, m.id), (ym.id, m.id)])).isOk
  let twoSinglesAccepted := (gM2.apply ⟨1⟩ (.declareBlockers #[(xm.id, b1.id), (ym.id, b2.id)])).isOk
  let aiObeysTwo := match Agent.choose gM2 ⟨1⟩ with
    | none => false
    | some act =>
      match gM2.apply ⟨1⟩ act with
      | .ok gM3 => !(gM3.blockersOf b1.id).isEmpty && !(gM3.blockersOf b2.id).isEmpty
      | .error _ => false
  suboptimalRejected && optimalAccepted && aiObeysBoth &&
    menaceOnlyRejected && twoSinglesAccepted && aiObeysTwo

/-! ### PR Review Regression: CR 508.3b `Party Dude` Level 3 triggers when attacking an opponent's planeswalker -/

#guard
  let testPw : CardDef := fromOracle ["Test Walker", "{3}{U}", "Legendary Planeswalker — Jace",
    "Loyalty: 4", "+1: Draw a card."]
  let g0 := addToHand (addToHand (addToHand (addPermanent (addPermanent (addPermanent
    (everyColor tmtCardMain ⟨0⟩ 10) partyDude ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    testPw ⟨1⟩ ⟨1⟩) mountain ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let g1 := g0.recordPutCounters (namedPermanent g0 "Test Walker").id .loyalty 4
  let pd := namedPermanent g1 "Party Dude"
  let g2 := Idle.settle (activateId g1 pd.id 0) 40
  let g3 := Idle.settle (activateId g2 pd.id 1) 40
  let gC := passBoth (skipTo g3 .beginningOfCombat 80)
  let bears := namedPermanent gC "Grizzly Bears"
  let pwObj := namedPermanent gC "Test Walker"
  -- Attack opponent's PLANESWALKER (not opponent directly): CR 508.3b triggers Party Dude Level 3!
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[bears.id] none #[] #[some pwObj.id])
  let gRes := match gAtt.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gAtt ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle gAtt 40
  -- Hand has 3 cards -> Grizzly Bears (2/2) gets +3/+3 -> 5/5!
  gRes.power (namedPermanent gRes "Grizzly Bears") == 5 &&
    gRes.toughness (namedPermanent gRes "Grizzly Bears") == 5

end Mtg.Engine.Tests.TeenageMutantNinjaTurtles
end

/-! ## Consolidated from `TeenageMutantNinjaTurtlesCommander.lean` -/

section
/-!
# Teenage Mutant Ninja Turtles Commander (TMC) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature TMC cards and engine
extensions:
- `Double Jump // Flying Kick`: Split card (CR 709) & Fuse (CR 702.102) —
  left half (`cast`), right half (`castSplitRight`), fused from hand
  (`castFused` applying left then right so 2/2 becomes 5/5 flying then deals 5),
  hand-only fuse enforcement (rejected from graveyard), combined mana value 4
  off the stack vs. half mana value 2 on the stack.
- `Coin of Mastery`: artifact-source mana (`ManaUnit.fromArtifact`) vs.
  non-artifact land mana for ETB `+1/+1` counters, plus Treasure creation.
- `Leonardo, the Balance`: optional once-each-turn token ETB trigger (declining
  first token still allows accepting second token; once accepted, third token
  doesn't re-trigger), plus `{W}{U}{B}{R}{G}` keyword pump.
- `Shellshock`: one target creature per opponent, Mutagen tokens created ONLY
  for creatures actually dealt damage (prevented damage yields no Mutagen).
- `Exploding Barrel`: CR 605.1a mana ability putting a `pressure` counter
  without using the stack, reducing the `{8}` 20-damage sacrifice activation.
- `Continue?`: returns up to four creature cards put into your graveyard from
  the battlefield this turn (ignoring creatures milled/discarded from hand).
- `Definitely Not a Turtle`: dies trigger looking at top 6 for a land or
  legendary Turtle card.
- `Donnie & April, Adorkable Duo`, `Mikey & Mona, Mutant Sitters`, and
  `Splinter & Leo, Father & Son`: distinct-player modal ETBs.
- `Game Over`: `{2}` cost reduction when a player's life ≤ half starting life.
- `Special Move`: choose two of three modal options (including `"any other
  target"` sacrifice).
- `Swift Demise`: deals 1 damage then destroys each opponent creature dealt
  damage this turn.
- `Turtle Tracks`: any number of target players may search for a basic land.
- `Study the Classics`, `Wave Goodbye`, and `Spire Garden` /
  `Undergrowth Stadium`.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerMain : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck },
      { name := "P1", deck },
      { name := "P2", deck }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def treasureTok : CardDef :=
  fromOracle [
    "Treasure",
    "Artifact — Treasure",
    "Token",
    "{T}, Sacrifice this token: Add one mana of any color."
  ]

private def mutagenTok : CardDef :=
  card "Mutagen" #[.artifact] (subtypes := #[.mutagen]) (isToken := true)

/-! ### `Double Jump // Flying Kick` (Split card CR 709 & Fuse CR 702.102) -/

#guard
  -- 1. Combined MV off the stack is 2 + 2 = 4 (CR 202.3d / 709.4b).
  -- 2. Cast left half (`Double Jump`, {1}{U}, MV 2 on stack): puts flying counter + sets 5/5 until EOT.
  let g0 := addPermanent (withBlueMana (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let mvHand4 := g0.objectManaValue dj == 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dj.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let mvStackLeft2 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 2
  let g2 := Idle.settle g1 40
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  let restoredFull := (g2.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Double Jump")).any
    (fun o => o.printed.splitFace.isSome && g2.objectManaValue o == 4)
  mvHand4 && mvStackLeft2 && g2.hasSimpleKeyword bearsAfter .flying &&
    g2.power bearsAfter == 5 && g2.toughness bearsAfter == 5 && restoredFull

#guard
  -- 3. Cast right half (`Flying Kick`, {1}{R}, MV 2 on stack): Hill Giant (3/3) deals 3 to opp's Craw Wurm (6/4).
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2)
    hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let giant := namedPermanent g0 "Hill Giant"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight dj.id))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay
  let mvStackRight2 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 2
  let g2 := Idle.settle g1 40
  mvStackRight2 && (namedPermanent g2 "Craw Wurm").status.damage == 3

#guard
  -- 4. Cast FUSED (`Double Jump // Flying Kick`, {1}{U} + {1}{R} = {2}{U}{R}, MV 4 on stack) from hand:
  -- Left resolves FIRST (Grizzly Bears 2/2 -> 5/5 with flying), then Right resolves (5/5 deals 5 to 6/4 Craw Wurm, killing it!)
  -- 5. Fusing from graveyard is REJECTED (CR 702.102a hand-only)!
  let g0 := addPermanent (addPermanent (withBlueMana (withRedMana
    (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let bears := namedPermanent g0 "Grizzly Bears"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castFused dj.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay
  let mvStackFused4 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 4
  let g2 := Idle.settle g1 40
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  let djGy := namedGraveyardCard g2 ⟨0⟩ "Double Jump"
  let fuseFromGyRejected := isErr (g2.apply ⟨0⟩ (.castFused djGy.id))
  mvStackFused4 && g2.hasSimpleKeyword bearsAfter .flying &&
    !onBattlefield g2 "Craw Wurm" && fuseFromGyRejected

/-! ### `Coin of Mastery` (artifact-source mana vs. non-artifact mana) -/

#guard
  -- Cast Hill Giant ({3}{R}) using 1 Treasure mana (artifact source!) + 1 Sol Ring ({C}{C}, artifact source!) +
  -- 1 Mountain ({R}, NOT artifact!) -> 3 mana from artifact sources -> enters with 3 +1/+1 counters!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToHand tmcCardMain hillGiant ⟨0⟩) coinOfMastery ⟨0⟩ ⟨0⟩)
    solRing ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) treasureTok ⟨0⟩ ⟨0⟩
  let sr := namedPermanent g0 "Sol Ring"
  let mtn := namedPermanent g0 "Mountain"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana sr.id .colorless)
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana mtn.id (.colored .red))
  let tr := namedPermanent g2 "Treasure"
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana tr.id (.colored .red))
  let hg := handCardNamed g3 ⟨0⟩ "Hill Giant"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  counters g4 "Hill Giant" == 3

/-! ### `Leonardo, the Balance` (optional once-each-turn decline-then-accept & WUBRG pump) -/

#guard
  -- Decline on first token entering -> still triggers on second token -> accept (+1/+1 on all creatures) ->
  -- third token entering does NOT put counters (once-each-turn limit spent)!
  let enterMut (g : Game) : Game := (g.createKindTokens ⟨0⟩ (.predefined .mutagen #[]) 1).receivePriority ⟨0⟩
  let g0 := addPermanent (everyColor tmcCardMain ⟨0⟩ 2) leonardoTheBalance ⟨0⟩ ⟨0⟩
  let g1 := passBoth (enterMut g0)
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
    | _ => Idle.settle g1 40
  let zeroAfterDecline := counters g2 "Leonardo, the Balance" == 0
  let g3 := passBoth (enterMut g2)
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  let oneAfterAccept := counters g4 "Leonardo, the Balance" == 1
  let g5 := Idle.settle (enterMut g4) 40
  let stillOne := counters g5 "Leonardo, the Balance" == 1
  let leo := namedPermanent g5 "Leonardo, the Balance"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate leo.id 0)) ⟨0⟩ .pay) 40
  let leoAfter := namedPermanent g6 "Leonardo, the Balance"
  zeroAfterDecline && oneAfterAccept && stillOne &&
    g6.hasSimpleKeyword leoAfter .menace && g6.hasSimpleKeyword leoAfter .trample &&
    g6.hasSimpleKeyword leoAfter .lifelink

/-! ### `Shellshock` (Mutagen only for creatures actually dealt damage; prevented damage yields 0) -/

#guard
  -- Case 1: Shellshock X = 2 targeting opponent's Grizzly Bears -> deals 2 damage (kills Bears) & creates 1 Mutagen!
  let g0 := addPermanent (withRedMana (addToHand tmcCardMain shellshock ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shellshock"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.targets #[.permanent bears.id])) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let case1Ok := !onBattlefield g2 "Grizzly Bears" && creaturesNamed g2 "Mutagen" == 1
  -- Case 2: Opponent controls Vigor + Grizzly Bears -> Vigor prevents all damage to Bears -> 0 Mutagen created!
  let g3 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain shellshock ⟨0⟩) ⟨0⟩ 3)
    vigor ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let sh2 := handCardNamed g3 ⟨0⟩ "Shellshock"
  let bears2 := namedPermanent g3 "Grizzly Bears"
  let g4 := mustApply (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast sh2.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.targets #[.permanent bears2.id])) ⟨0⟩ .pay
  let g5 := Idle.settle g4 40
  let case2Ok := counters g5 "Grizzly Bears" == 2 && creaturesNamed g5 "Mutagen" == 0
  case1Ok && case2Ok

/-! ### `Exploding Barrel` (CR 605.1a mana ability + pressure counters + activation cost reduction) -/

#guard
  -- Tap Exploding Barrel for {R} (doesn't use stack!) -> adds {R} AND puts 1 pressure counter!
  -- With 3 pressure counters, {8} activation costs {5} -> deals 20 damage to opponent's Craw Wurm!
  let g0 := addPermanent (addPermanent tmcCardMain explodingBarrel ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let eb := namedPermanent g0 "Exploding Barrel"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility eb.id 0 #[.colored .red])
  let noStackAndPressure := g1.stack.isEmpty && (namedPermanent g1 "Exploding Barrel").status.pressure == 1
  let g2 := withRedMana (setTapped (g1.recordPutCounters eb.id .pressure 2) eb.id false) ⟨0⟩ 4
  let wurm := namedPermanent g2 "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate eb.id 1))
    ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay) 40
  noStackAndPressure && !onBattlefield g3 "Exploding Barrel" && !onBattlefield g3 "Craw Wurm"

/-! ### `Continue?` (reanimates only creatures put into graveyard from battlefield this turn) -/

#guard
  -- Grizzly Bears dies from battlefield this turn; Hill Giant was discarded from hand ->
  -- Continue? can target Grizzly Bears, CANNOT target Hill Giant!
  let g0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand (addToHand tmcCardMain continueCard ⟨0⟩) shock ⟨0⟩) hillGiant ⟨0⟩)
    ⟨0⟩ 1) ⟨0⟩ 2) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let hg := handCardNamed g1 ⟨0⟩ "Hill Giant"
  let g2 := g1.discardFromHand ⟨0⟩ hg.id
  let cont := handCardNamed g2 ⟨0⟩ "Continue?"
  let bearsGy := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  let hgGy := namedGraveyardCard g2 ⟨0⟩ "Hill Giant"
  let hgRejected := isErr ((g2.apply ⟨0⟩ (.cast cont.id)).bind (fun gx => gx.apply ⟨0⟩ (.targets #[.card hgGy.id])))
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast cont.id))
    ⟨0⟩ (.targets #[.card bearsGy.id])) ⟨0⟩ .pay) 40
  hgRejected && onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Hill Giant"

/-! ### `Game Over` (costs `{2}` less if a player's life ≤ half starting life total) -/

#guard
  -- Starting life 20: at 11 life, costs {3}{B}{B} (5 mana); at 10 life (≤ half of 20), costs {1}{B}{B} (3 mana)!
  let g0 := addPermanent (withBlackMana (addToHand tmcCardMain gameOver ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g11 := g0.setLife ⟨1⟩ 11 "test"
  let go11 := handCardNamed g11 ⟨0⟩ "Game Over"
  let costAt11 := g11.playManaCost go11 go11.printed ==
    { symbols := #[.generic 3, .colored .black, .colored .black] }
  let g10 := g0.setLife ⟨1⟩ 10 "test"
  let go10 := handCardNamed g10 ⟨0⟩ "Game Over"
  let costAt10 := g10.playManaCost go10 go10.printed ==
    { symbols := #[.generic 1, .colored .black, .colored .black] }
  let gDone := Idle.settle (mustApply (mustApply g10 ⟨0⟩ (.cast go10.id)) ⟨0⟩ .pay) 40
  costAt11 && costAt10 && !onBattlefield gDone "Grizzly Bears"

/-! ### `Swift Demise` (deals 1 damage then destroys each opponent creature dealt damage this turn) -/

#guard
  -- Deal 1 damage to opponent's Hill Giant (3/3), and opponent's Craw Wurm (6/4) already took 1 earlier ->
  -- BOTH Hill Giant AND Craw Wurm are destroyed, while your own damaged Grizzly Bears survives!
  let g0 := addPermanent (addPermanent (addPermanent
    (withBlackMana (addToHand tmcCardMain swiftDemise ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let wurm := namedPermanent g0 "Craw Wurm"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.dealDamageToPermanent wurm 1).dealDamageToPermanent bears 1
  let sd := handCardNamed g1 ⟨0⟩ "Swift Demise"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sd.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Hill Giant" && !onBattlefield g2 "Craw Wurm" && onBattlefield g2 "Grizzly Bears"

/-! ### `Special Move` (choose two: Jump Kick + Foot Toss with `"any other target"`) -/

#guard
  -- Choose Jump Kick (destroy opponent's Sol Ring) and Foot Toss (Hill Giant 3/3 deals 3 to opponent, then sacrifices!)
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain specialMove ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩
  let sm := handCardNamed g0 ⟨0⟩ "Special Move"
  let sr := namedPermanent g0 "Sol Ring"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent sr.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  !onBattlefield g3 "Sol Ring" && !onBattlefield g3 "Hill Giant" && life g3 ⟨1⟩ == 17

/-! ### `Turtle Tracks` (any number of target players may search for a basic land onto the battlefield) -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (withGreenMana (addToHand tmcCardMain turtleTracks ⟨0⟩) ⟨0⟩ 3)
    forest ⟨0⟩) plains ⟨1⟩
  let tt := handCardNamed g0 ⟨0⟩ "Turtle Tracks"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tt.id))
    ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- P0 accepts & finds Forest, P1 accepts & finds Plains
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g2 ⟨0⟩ .accept
    | _ => g2
  let forLib := (g3.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Forest")).get!
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ (.choosePermanents #[forLib.id])
    | _ => g3
  let g5 := match g4.pending with
    | .resolutionChoice ⟨1⟩ _ => mustApply g4 ⟨1⟩ .accept
    | _ => g4
  let plLib := (g5.objects.find? (fun o => o.zone == .library ⟨1⟩ && o.name == "Plains")).get!
  let g6 := match g5.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g5 ⟨1⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g5 40
  onBattlefield g6 "Forest" && onBattlefield g6 "Plains"

/-! ### `Definitely Not a Turtle` (top-6 search for land or legendary Turtle card) -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent
    (withRedMana (addToHand tmcCardMain shock ⟨0⟩) ⟨0⟩ 1)
    definitelyNotATurtle ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) leonardoTheBalance ⟨0⟩
  let dnt := namedPermanent g0 "Definitely Not a Turtle"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent dnt.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  let leoLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Leonardo, the Balance")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[leoLib.id])) 40
    | _ => Idle.settle g2 40
  inHand g3 ⟨0⟩ "Leonardo, the Balance"

/-! ### `Donnie & April`, `Study the Classics`, `Wave Goodbye`, `Spire Garden` -/

#guard
  -- Donnie & April: mode 1 P0 draws 2, mode 2 P1 returns Shock from graveyard to hand (distinct targets!)
  let g0 := addToGraveyard (withBlueMana (addToHand tmcCardMain donnieAndAprilAdorkableDuo ⟨0⟩) ⟨0⟩ 5)
    shock ⟨1⟩
  let da := handCardNamed g0 ⟨0⟩ "Donnie & April, Adorkable Duo"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast da.id)) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let g3 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.player ⟨1⟩)))
  let shGy := namedGraveyardCard g3 ⟨1⟩ "Shock"
  let g4 := match g3.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[shGy.id])) 40
    | _ => Idle.settle g3 40
  handSize g4 ⟨0⟩ == 2 && inHand g4 ⟨1⟩ "Shock"

#guard
  -- Study the Classics (+1/+1 counter then double, gain life equal to counters) + Wave Goodbye (bounces creatures without +1/+1)
  let g0 := addPermanent (addPermanent (withGreenMana (withBlueMana
    (addToHand (addToHand tmcCardMain studyTheClassics ⟨0⟩) waveGoodbye ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := plusOnes g0 "Grizzly Bears" 2
  let sc := handCardNamed g1 ⟨0⟩ "Study the Classics"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sc.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let wg := handCardNamed g2 ⟨0⟩ "Wave Goodbye"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast wg.id)) ⟨0⟩ .pay) 40
  counters g3 "Grizzly Bears" == 6 && life g3 ⟨0⟩ == 26 &&
    onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Hill Giant" && inHand g3 ⟨1⟩ "Hill Giant"

#guard
  -- Spire Garden & Undergrowth Stadium: enter tapped in 2-player (1 opponent), untapped in 3-player (2 opponents)!
  let g2p := mustApply (addToHand tmcCardMain spireGarden ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand tmcCardMain spireGarden ⟨0⟩) ⟨0⟩ "Spire Garden").id)
  let g3p := mustApply (addToHand threePlayerMain undergrowthStadium ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand threePlayerMain undergrowthStadium ⟨0⟩) ⟨0⟩ "Undergrowth Stadium").id)
  (namedPermanent g2p "Spire Garden").status.tapped &&
    !(namedPermanent g3p "Undergrowth Stadium").status.tapped

end Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander
end

/-! ## Consolidated from `TeenageMutantNinjaTurtlesSourceMaterial.lean` -/

section
/-!
# Teenage Mutant Ninja Turtles Source Material (PZA) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature PZA cards and newly added
Comprehensive Rules keywords:
- `Undercity Sewers` (unruled): enters tapped, surveil 1 (to graveyard or kept
  on top), and intrinsic `{T}: Add {U}` / `{T}: Add {B}` from Island Swamp
  basic land types (CR 305.6).
- `Graft` (CR 702.58): `Cytoplast Manipulator` enters with two `+1/+1` counters,
  optionally moves a `+1/+1` counter onto another entering creature (accept and
  decline), respects CR 122.5 counter-placement prevention, and works
  cumulatively across multiple Graft instances.
- `Modular` (CR 702.43): `Arcbound Ravager` enters with one `+1/+1` counter,
  sacrifices artifacts for `+1/+1` counters, optionally puts its `+1/+1`
  counters on target artifact creature when it dies (accept and decline), and
  works cumulatively across multiple Modular instances.
- `Riot` (CR 702.136): `Rhythm of the Wild` grants riot to nontoken creatures
  only (tokens do not get riot).
- PZA reprints: `Brainstorm`, `Metallic Mimic`, `Path to Exile`, and
  `Underworld Breach` resolve cleanly from `teenageMutantNinjaTurtlesSourceMaterialCards`.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def solemFixture : CardDef :=
  { name := "No Counter Ward"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.game (.cantHaveCountersPutOn
      { zones := .battlefield, pred := .hasType .creature } (some .plusOnePlusOne)))] }

private def doubleGraftFixture : CardDef :=
  fromOracle [
    "Double Grafter",
    "{3}{U}",
    "Creature — Mutant",
    "0/0",
    "Graft 1",
    "Graft 2"
  ]

private def doubleModularFixture : CardDef :=
  fromOracle [
    "Double Modular Bot",
    "{3}",
    "Artifact Creature — Construct",
    "0/0",
    "Modular 1",
    "Modular 2"
  ]

private def artifactBear : CardDef :=
  fromOracle [
    "Iron Bear",
    "{2}",
    "Artifact Creature — Bear",
    "2/2"
  ]

private def soldierTokenCard : CardDef :=
  fromOracle [
    "Soldier",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

/-! ### `Undercity Sewers` (unruled PZA land: enters tapped, surveil 1, Island Swamp mana) -/

#guard
  -- Playing Undercity Sewers enters tapped and triggers surveil 1; putting top card into graveyard works.
  let g0 := addToLibraryTop (addToHand pzaCardMain undercitySewers ⟨0⟩) grizzlyBears ⟨0⟩
  let landId := (handCardNamed g0 ⟨0⟩ "Undercity Sewers").id
  let g1 := mustApply g0 ⟨0⟩ (.playLand landId)
  let sewers := namedPermanent g1 "Undercity Sewers"
  let enteredTapped := sewers.status.tapped
  let g2 := resolveTop g1
  let (g3, surveilOk) :=
    match g2.pending with
    | .surveil p count _ =>
      let ids := g2.scryLookedIds p count
      (mustApply g2 p (.surveil #[] #[ids[0]!]), true)
    | _ => (g2, false)
  let milledBear := inGraveyard g3 ⟨0⟩ "Grizzly Bears"
  -- Untapped Undercity Sewers has intrinsic {T}: Add {U} and {T}: Add {B} (CR 305.6).
  let gU := addPermanent pzaCardMain undercitySewers ⟨0⟩ ⟨0⟩
  let uId := (namedPermanent gU "Undercity Sewers").id
  let gU1 := mustApply gU ⟨0⟩ (.tapForMana uId (.colored .blue))
  let gB1 := mustApply gU ⟨0⟩ (.tapForMana uId (.colored .black))
  let manaOk := (gU1.player ⟨0⟩).manaPool.total == 1 && (gB1.player ⟨0⟩).manaPool.total == 1 &&
    (gU1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    (gB1.player ⟨0⟩).manaPool.get (.colored .black) == 1
  enteredTapped && surveilOk && milledBear && manaOk

#guard
  -- Surveil 1 keeping the card on top leaves it on top of library.
  let g0 := addToLibraryTop (addToHand pzaCardMain undercitySewers ⟨0⟩) lightningBolt ⟨0⟩
  let landId := (handCardNamed g0 ⟨0⟩ "Undercity Sewers").id
  let g1 := resolveTop (mustApply g0 ⟨0⟩ (.playLand landId))
  let g2 :=
    match g1.pending with
    | .surveil p count _ =>
      let ids := g1.scryLookedIds p count
      mustApply g1 p (.surveil ids #[])
    | _ => g1
  !inGraveyard g2 ⟨0⟩ "Lightning Bolt" && libraryTopName g2 ⟨0⟩ == "Lightning Bolt"

/-! ### `Graft` (CR 702.58): ETB counters, optional move, CR 122.5 prevention, cumulative -/

#guard
  -- Cytoplast Manipulator enters with two +1/+1 counters (2/2); when Grizzly Bears enters,
  -- accepting moves one +1/+1 counter (Manipulator 1/1, Bears 3/3); declining leaves counters unchanged.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 cytoplastManipulator)
  let manip0 := namedPermanent g1 "Cytoplast Manipulator"
  let entersWith2 := manip0.status.plusOnePlusOne == 2 && power g1 "Cytoplast Manipulator" == 2
  -- Cast Grizzly Bears -> Graft triggers -> accept moving a +1/+1 counter
  let gBearsOn := passBoth (castFra g1 grizzlyBears)
  let g2 := passBoth gBearsOn
  let gAccept :=
    match g2.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g2 ⟨0⟩ .accept) 20
    | _ => g2
  let acceptedOk :=
    (namedPermanent gAccept "Cytoplast Manipulator").status.plusOnePlusOne == 1 &&
    (namedPermanent gAccept "Grizzly Bears").status.plusOnePlusOne == 1 &&
    power gAccept "Grizzly Bears" == 3
  -- Decline path: counters stay on Cytoplast Manipulator
  let gDecline :=
    match g2.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g2 ⟨0⟩ .decline) 20
    | _ => g2
  let declinedOk :=
    (namedPermanent gDecline "Cytoplast Manipulator").status.plusOnePlusOne == 2 &&
    (namedPermanent gDecline "Grizzly Bears").status.plusOnePlusOne == 0
  entersWith2 && acceptedOk && declinedOk

#guard
  -- CR 122.5: If the entering creature can't have +1/+1 counters put on it, Graft move does not remove a counter.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 cytoplastManipulator)
  let g2 := addPermanent g1 solemFixture ⟨1⟩ ⟨1⟩
  let g3 := passBoth (passBoth (castFra g2 grizzlyBears))
  let g4 :=
    match g3.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
    | _ => g3
  (namedPermanent g4 "Cytoplast Manipulator").status.plusOnePlusOne == 2 &&
    (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 0

#guard
  -- CR 702.58b: Multiple Graft instances are cumulative (Graft 1 + Graft 2 enters with 3 +1/+1 counters
  -- and triggers twice when another creature enters).
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 doubleGraftFixture)
  let startsWith3 := (namedPermanent g1 "Double Grafter").status.plusOnePlusOne == 3
  -- Grizzly Bears resolves, triggering 2 Graft instances onto stack
  let gBearsOn := passBoth (castFra g1 grizzlyBears)
  let twoTriggersOnStack := gBearsOn.stack.size == 2
  -- Resolve both triggers and accept moving a counter twice (3 -> 1 on Grafter, 0 -> 2 on Bears)
  let gT1 := passBoth gBearsOn
  let gA1 := match gT1.pending with | .resolutionChoice .. => mustApply gT1 ⟨0⟩ .accept | _ => gT1
  let gT2 := passBoth gA1
  let gA2 := match gT2.pending with | .resolutionChoice .. => Idle.settle (mustApply gT2 ⟨0⟩ .accept) 20 | _ => gT2
  startsWith3 && twoTriggersOnStack &&
    (namedPermanent gA2 "Double Grafter").status.plusOnePlusOne == 1 &&
    (namedPermanent gA2 "Grizzly Bears").status.plusOnePlusOne == 2

/-! ### `Modular` (CR 702.43): ETB counters, optional dies transfer, cumulative -/

#guard
  -- Arcbound Ravager enters with 1 +1/+1 counter; sacrificing an artifact grows it to 2;
  -- when it dies, accepting Modular moves its 2 +1/+1 counters to target artifact creature; declining moves 0.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := addPermanent (resolved (castFra g0 arcboundRavager)) artifactBear ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 shadowspear ⟨0⟩ ⟨0⟩
  let enters1 := (namedPermanent g1 "Arcbound Ravager").status.plusOnePlusOne == 1
  let ravId := (namedPermanent g1 "Arcbound Ravager").id
  let spearId := (namedPermanent g1 "Shadowspear").id
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ravId 0)) ⟨0⟩ (.choosePermanents #[spearId])) 20
  let grew2 := (namedPermanent g2 "Arcbound Ravager").status.plusOnePlusOne == 2
  -- Bolt Ravager for 3 -> dies -> Modular triggers targeting Iron Bear
  let bearId := (namedPermanent g2 "Iron Bear").id
  let g3 := castFra g2 lightningBolt [.target (.permanent ravId)]
  let g4 := passBoth g3 -- Bolt resolves, Ravager dies, Modular triggers
  let g5 :=
    match g4.pending with
    | .chooseTargets p => mustApply g4 p (.target (.permanent bearId))
    | _ => g4
  let g6 := passBoth g5 -- Modular trigger resolves -> optional prompt
  let gAcc :=
    match g6.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g6 ⟨0⟩ .accept) 20
    | _ => g6
  let gDec :=
    match g6.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g6 ⟨0⟩ .decline) 20
    | _ => g6
  enters1 && grew2 &&
    !onBattlefield gAcc "Arcbound Ravager" &&
    (namedPermanent gAcc "Iron Bear").status.plusOnePlusOne == 2 &&
    (namedPermanent gDec "Iron Bear").status.plusOnePlusOne == 0

#guard
  -- CR 702.43b: Multiple Modular instances are cumulative (Modular 1 + Modular 2 enters with 3 +1/+1 counters
  -- and triggers twice on death).
  let g0 := addPermanent (everyColor pzaCardMain ⟨0⟩ 10) artifactBear ⟨0⟩ ⟨0⟩
  let g1 := resolved (castFra g0 doubleModularFixture)
  let starts3 := (namedPermanent g1 "Double Modular Bot").status.plusOnePlusOne == 3
  let botId := (namedPermanent g1 "Double Modular Bot").id
  let g2 := passBoth (castFra g1 lightningBolt [.target (.permanent botId)])
  -- Both modular triggers exist (either waiting to order/target or on stack)
  let twoMod :=
    match g2.pending with
    | .chooseTriggerToStack _ => g2.waitingTriggers.size == 2
    | .chooseTargets _ => g2.waitingTriggers.size + 1 == 2
    | _ => g2.stack.size == 2
  starts3 && twoMod

/-! ### `Rhythm of the Wild`: tokens do NOT gain riot -/

#guard
  let g0 := addPermanent pzaCardMain rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let (g1, tok) := g0.createToken ⟨0⟩ soldierTokenCard
  let tokObj := (g1.findObject? tok.id).getD tok
  g1.pending == .none && tokObj.status.plusOnePlusOne == 0 && !g1.hasHaste tokObj

/-! ### PZA reprints sanity check -/

#guard
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Brainstorm") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Metallic Mimic") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Path to Exile") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Underworld Breach")

end Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial
end

/-! ## Consolidated from `LorwynEclipsed.lean` -/

section
/-!
# Lorwyn Eclipsed (ECL) card & mechanic smoke tests

Live `Game` checks exercising signature ECL cards and runtime extensions:
- `Pyrrhic Strike`: optional blight 1 announced BEFORE modal choice unlocks
  choosing two modes instead of one.
- `Soul Immolation`: mandatory `blight X` additional cast cost.
- `Foraging Wickermaw`: `{1}: Add one mana of any color. This creature becomes
  that color until end of turn.` works as a mana ability and updates color.
- `Winnowing`: chooses one creature per player, then each player sacrifices all
  other creatures they control not sharing a creature type with their chosen
  creature.
- `End-Blaze Epiphany`: exiles X cards and chooses one of them to play this turn.
- `Rhys, the Evermore`: removing any chosen number (`0..total`) of counters from
  target creature and granting persist.
- `Bogslither's Embrace`: blight 1 OR pay `{2}` additional cost choice.
-/

namespace Mtg.Engine.Tests.LorwynEclipsed

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-! ### `Pyrrhic Strike` (optional blight before modal choice -> 1 mode vs. 2 modes) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain pyrrhicStrike ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) springleafDrum ⟨1⟩ ⟨1⟩
  let ps := handCardNamed g0 ⟨0⟩ "Pyrrhic Strike"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let drum := namedPermanent g0 "Springleaf Drum"
  -- Branch A: Accept optional blight 2 -> unlocks BOTH modes (destroy artifact + destroy creature MV >= 3)!
  let g1 := mustApply g0 ⟨0⟩ (.cast ps.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- blight 2
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.target (.permanent drum.id))) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g6 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[bears.id])) 40
  let bothModesWorked := !onBattlefield g6 "Springleaf Drum" && !onBattlefield g6 "Hill Giant" &&
    !onBattlefield g6 "Grizzly Bears" && inGraveyard g6 ⟨0⟩ "Grizzly Bears"
  -- Branch B: Decline optional blight 1 -> only 1 mode (destroy artifact)!
  let gB1 := mustApply g0 ⟨0⟩ (.cast ps.id)
  let gB2 := mustApply gB1 ⟨0⟩ .decline
  let gB3 := mustApply gB2 ⟨0⟩ (.chooseMode 0)
  let gB4 := mustApply gB3 ⟨0⟩ (.target (.permanent drum.id))
  let gB5 := Idle.settle (mustApply gB4 ⟨0⟩ .pay) 40
  let oneModeWorked := !onBattlefield gB5 "Springleaf Drum" && onBattlefield gB5 "Hill Giant" &&
    (namedPermanent gB5 "Grizzly Bears").status.minusOneMinusOne == 0
  bothModesWorked && oneModeWorked

/-! ### `Soul Immolation` (mandatory `blight X` cast cost) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain soulImmolation ⟨0⟩) ⟨0⟩ 6)
    crawWurm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let si := handCardNamed g0 ⟨0⟩ "Soul Immolation"
  let cw := namedPermanent g0 "Craw Wurm"
  -- Choose X = 2 -> pay mana, then must blight 2 on Craw Wurm (6/4 -> 4/2 with 2 -1/-1 counters)
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast si.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id])) 40
  -- Deals X=2 damage to each opponent (opp life 20 -> 18) and Craw Wurm has 2 -1/-1 counters!
  life g3 ⟨1⟩ == 18 && (namedPermanent g3 "Craw Wurm").status.minusOneMinusOne == 2

/-! ### `Foraging Wickermaw` (mana ability sets color to chosen color until EOT) -/

#guard
  let g0 := withRedMana (addPermanent eclCardMain foragingWickermaw ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let wm := namedPermanent g0 "Foraging Wickermaw"
  let initiallyColorless := g0.colors wm == ColorSet.empty
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility wm.id 0 #[.colored .blue] #[])
  let wm1 := namedPermanent g1 "Foraging Wickermaw"
  initiallyColorless && (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    g1.colors wm1 == ColorSet.singleton .blue

/-! ### `Winnowing` (choose 1 creature per player; sacrifice all others not sharing a creature type) -/

#guard
  -- Player 0 controls Llanowar Elves (Elf), Lys Alana Dignitary (Elf), and Grizzly Bears (Bear).
  -- Player 1 controls Raging Goblin (Goblin) and Hill Giant (Giant).
  -- Choose Llanowar Elves for p0 (keeps both Elves, sacrifices Bears!) and Raging Goblin for p1 (keeps Goblin, sacrifices Giant!).
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (everyColor (addToHand eclCardMain winnowing ⟨0⟩) ⟨0⟩ 8)
    llanowarElves ⟨0⟩ ⟨0⟩) lysAlanaDignitary ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    ragingGoblin ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let win := handCardNamed g0 ⟨0⟩ "Winnowing"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast win.id)) ⟨0⟩ .pay)
  let e0 := namedPermanent g1 "Llanowar Elves"
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[e0.id])
  let g1Gob := namedPermanent g2 "Raging Goblin"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[g1Gob.id])) 40
  onBattlefield g3 "Llanowar Elves" && onBattlefield g3 "Lys Alana Dignitary" &&
    !onBattlefield g3 "Grizzly Bears" &&
    onBattlefield g3 "Raging Goblin" && !onBattlefield g3 "Hill Giant"

/-! ### `Rhys, the Evermore` (remove any number `0..total` of counters + grant persist) -/

#guard
  -- Craw Wurm has 3 +1/+1 counters -> activate Rhys targeting Craw Wurm, remove 1 counter (.chooseMode 0) then stop (.decline)!
  let g0 := plusOnes (addPermanent (addPermanent (everyColor eclCardMain ⟨0⟩ 6)
    rhysTheEvermore ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) "Craw Wurm" 3
  let rhys := namedPermanent g0 "Rhys, the Evermore"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate rhys.id 0)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
  -- Removed exactly 1 counter (3 -> 2)!
  counters g3 "Craw Wurm" == 2

/-! ### `Bogslither's Embrace` (blight 1 OR pay `{2}` additional cost) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain bogslithersEmbrace ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let be := handCardNamed g0 ⟨0⟩ "Bogslither's Embrace"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Choose blight 1 (false = alternative non-generic cost) -> costs only {1}{B}, pay mana, blight Bears, exiles Giant!
  let g1 := mustApply g0 ⟨0⟩ (.cast be.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseAdditionalCost false)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g5 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id])) 40
  inExile g5 "Hill Giant" && (namedPermanent g5 "Grizzly Bears").status.minusOneMinusOne == 1

/-! ### Blight APNAP pause-resumption & `stepObjects` delivery (`afterBlightLoop`) -/

private def withCompetingMinusOneReplacements (g : Game) (p : PlayerId) (targetId : ObjectId) : Game :=
  let c : EventCause := .gameRule .staticAbility
  let rAdd : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some targetId, counterKind := some .minusOneMinusOne }
    source := some targetId, controller := some p, affectedPlayer := p
    kind := .modifyCountersPut (some targetId) (some .minusOneMinusOne) 1 1
  }
  let rMul : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := some targetId, counterKind := some .minusOneMinusOne }
    source := none, controller := some p, affectedPlayer := p
    kind := .modifyCountersPut (some targetId) (some .minusOneMinusOne) 0 2
  }
  (g.createEffect (.replacement rAdd) (cause := some c)).createEffect (.replacement rMul) (cause := some c)

private def drainReplacements (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | fuel + 1 =>
      match g.pending with
      | .chooseReplacement who choices =>
        match choices[0]? with
        | some ch => go (mustApply g who (.chooseReplacement ch)) fuel
        | none => g
      | _ => g
  go g 16

#guard
  -- Case A: 3-player APNAP `"each opponent blights 1"` (like High Perfect Morcant).
  -- Opponent 1's blight pauses on competing -1/-1 counter replacements; after resolving,
  -- `.afterBlightLoop` resumes and opponent 2 still blights 1!
  let raw3 := match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck },
        { name := "P1", deck := testGreenDeck },
        { name := "P2", deck := testRedDeck }],
      startingPlayer := some 0 } with
    | .ok g => keepOpeningHands g 12
    | .error e => panic! e
  let base3 := skipTo raw3 .precombatMain 60
  let g0 := addPermanent (addPermanent base3 gutsplitterGang ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let gang1 := namedPermanent g0 "Gutsplitter Gang"
  let g1 := withCompetingMinusOneReplacements g0 ⟨1⟩ gang1.id
  let oppBlightEff : Effect := { body := .player (.blight .opponents (.const 1)) }
  let gPaused := g1.applyEffect ⟨0⟩ oppBlightEff #[]
  let pausedOnP1 := match gPaused.pending with | .chooseReplacement ⟨1⟩ _ => true | _ => false
  let p2NotYet := (namedPermanent gPaused "Grizzly Bears").status.minusOneMinusOne == 0
  let gDone := (Idle.settle (drainReplacements gPaused) 40).checkSBA
  let p1Blighted := (namedPermanent gDone "Gutsplitter Gang").status.minusOneMinusOne >= 3
  let p2Blighted := (namedPermanent gDone "Grizzly Bears").status.minusOneMinusOne == 1
  -- Case A2: same 3-player terminal `"each opponent blights 1"`, but P1 has 2 creatures so
  -- `.chooseBlightTarget` opens with no suspended `.interp` frame (`topInterp? = none`),
  -- pauses on replacement, and must still chain `.afterBlightLoop` so P2 blights 1!
  let g20 := addPermanent (addPermanent (addPermanent base3 gutsplitterGang ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let gang21 := namedPermanent g20 "Gutsplitter Gang"
  let g21 := withCompetingMinusOneReplacements g20 ⟨1⟩ gang21.id
  let g2Ask := g21.applyEffect ⟨0⟩ oppBlightEff #[]
  let g2Paused := mustApply g2Ask ⟨1⟩ (.choosePermanents #[gang21.id])
  let paused2OnP1 := match g2Paused.pending with | .chooseReplacement ⟨1⟩ _ => true | _ => false
  let p22NotYet := (namedPermanent g2Paused "Grizzly Bears").status.minusOneMinusOne == 0
  let g2Done := (Idle.settle (drainReplacements g2Paused) 40).checkSBA
  let p12Blighted := (namedPermanent g2Done "Gutsplitter Gang").status.minusOneMinusOne >= 3
  let p22Blighted := (namedPermanent g2Done "Grizzly Bears").status.minusOneMinusOne == 1
  pausedOnP1 && p2NotYet && p1Blighted && p2Blighted &&
    paused2OnP1 && p22NotYet && p12Blighted && p22Blighted

#guard
  -- Case B: CR 701.68c `"the blighted creature"` (`stepObjects` of `.blight`, like Grub, Notorious Auntie)
  -- preserved across a counter-placement replacement pause for BOTH single-candidate auto-blight
  -- and multi-candidate `.chooseBlightTarget`!
  let copyBlightedEff : Effect := {
    body := .bind ⟨0⟩ (.player (.blight .you (.const 1)))
      (.create (.tokens .you (.const 1) (.copyOf (.stepObjects ⟨0⟩) #[])))
  }
  -- B1: 1 creature (auto-blight pauses on replacement -> resumes via `.afterBlightLoop` -> copies Gutsplitter Gang!)
  let gA0 := addPermanent eclCardMain gutsplitterGang ⟨0⟩ ⟨0⟩
  let gangA := namedPermanent gA0 "Gutsplitter Gang"
  let gA1 := withCompetingMinusOneReplacements gA0 ⟨0⟩ gangA.id
  let gAPaused := gA1.applyEffect ⟨0⟩ copyBlightedEff #[]
  let aPausedOk := match gAPaused.pending with | .chooseReplacement ⟨0⟩ _ => true | _ => false
  let gADone := (Idle.settle (drainReplacements gAPaused) 40).checkSBA
  let aCopied := creaturesNamed gADone "Gutsplitter Gang" == 2 &&
    gADone.battlefield.any (fun o => o.name == "Gutsplitter Gang" && o.printed.isToken)
  -- B2: 2 creatures (interactive `.chooseBlightTarget` -> pauses on replacement -> copies chosen Gutsplitter Gang!)
  let gB0 := addPermanent (addPermanent eclCardMain gutsplitterGang ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gangB := namedPermanent gB0 "Gutsplitter Gang"
  let gB1 := withCompetingMinusOneReplacements gB0 ⟨0⟩ gangB.id
  let gBAsk := gB1.applyEffect ⟨0⟩ copyBlightedEff #[]
  let gBPaused := mustApply gBAsk ⟨0⟩ (.choosePermanents #[gangB.id])
  let bPausedOk := match gBPaused.pending with | .chooseReplacement ⟨0⟩ _ => true | _ => false
  let gBDone := (Idle.settle (drainReplacements gBPaused) 40).checkSBA
  let bCopied := creaturesNamed gBDone "Gutsplitter Gang" == 2 &&
    creaturesNamed gBDone "Hill Giant" == 1 &&
    gBDone.battlefield.any (fun o => o.name == "Gutsplitter Gang" && o.printed.isToken)
  aPausedOk && aCopied && bPausedOk && bCopied

end Mtg.Engine.Tests.LorwynEclipsed
end

/-! ## Consolidated from `LorwynEclipsedCommander.lean` -/

section
/-!
# Lorwyn Eclipsed Commander (ECC) card & mechanic smoke tests

Live `Game` checks exercising signature ECC cards and runtime interactions:
- `Eventide's Shadow`: remove any chosen number of counters from among permanents.
- `Ferrafor, Young Yew`: creates Saprolings equal to counters among target player's
  creatures, and doubles counters on creatures.
- `Selvala, Heart of the Wilds`: ETB draw check (strictly greater power, tie blocks
  draw) and stackless mana ability (returns 0 mana when max power ≤ 0).
- `Slithermuse`: evoke + LTB choose opponent + draw difference.
- `The Scorpion God`: draw 1 card when a creature with `-1 / -1` counters dies
  (including itself) and return to hand at the beginning of the next end step
  only if still in the graveyard.
- `Black Sun's Zenith`: puts X `-1 / -1` counters on each creature and shuffles
  itself into its owner's library instead of going to the graveyard.
- `Riveteers Overlook`: ETB sacrifice + reflexive search trigger; if it leaves
  battlefield before ETB resolves, sacrifice fails and reflexive trigger does NOT fire.
- `Fire Covenant`: mandatory `pay X life` + divided damage; `X = 0` allows 0 targets.
- `Fertile Ground`: stackless CR 605.1b triggered mana ability adds extra mana.
- `Kodama's Reach`: searching for 1 basic land puts it onto battlefield tapped.
- `Realmwalker`: look at top of library and cast creature of chosen type from top.
- `Necroskitter`: opponent's creature with `-1 / -1` counter dies -> returns under
  your control without `-1 / -1` counters.
-/

namespace Mtg.Engine.Tests.LorwynEclipsedCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

/-! ### `Eventide's Shadow` (remove any number of counters from among permanents) -/

#guard
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccCardMain grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) eventidesShadow ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 2
  let g2 := g1.recordPutCounters cw.id .minusOneMinusOne 1
  let es := handCardNamed g2 ⟨0⟩ "Eventide's Shadow"
  let g3 := passUntilPending (mustApply (mustApply g2 ⟨0⟩ (.cast es.id)) ⟨0⟩ .pay) 10
  -- Choose to remove 1 counter (mode 0), then decline to finish removing counters!
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let totalAfter := (namedPermanent g5 "Grizzly Bears").status.plusOnePlusOne +
    (namedPermanent g5 "Craw Wurm").status.minusOneMinusOne
  totalAfter == 2

/-! ### `Ferrafor, Young Yew` (create Saprolings equal to counters among target player's creatures) -/

#guard
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccCardMain crawWurm ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) ferraforYoungYew ⟨0⟩) ⟨0⟩ 8
  let cw := namedPermanent g0 "Craw Wurm"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := g0.recordPutCounters cw.id .minusOneMinusOne 2
  let g2 := g1.recordPutCounters hg.id .plusOnePlusOne 1
  let fer := handCardNamed g2 ⟨0⟩ "Ferrafor, Young Yew"
  let g3 := passUntilPending (mustApply (mustApply g2 ⟨0⟩ (.cast fer.id)) ⟨0⟩ .pay) 10
  -- Target opponent (player 1) for Ferrafor's ETB trigger -> 3 total counters -> 3 Saproling tokens!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  creaturesNamed g4 "Saproling" == 3

/-! ### `Selvala, Heart of the Wilds` (strictly greater power draw + stackless mana ability) -/

#guard
  -- Selvala (2/3) on battlefield; casting Hill Giant (3/3) triggers draw (3 > 2 -> draw!),
  -- then casting second Hill Giant (3/3) ties power (3 == 3 -> NO draw!).
  let g0 := everyColor (addToHand (addToHand (addPermanent eccCardMain selvalaHeartOfTheWilds ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 10
  let hg1 := ((g0.player ⟨0⟩).hand.filter fun id => (g0.findObject? id).any (·.name == "Hill Giant"))[0]!
  let hg2 := ((g0.player ⟨0⟩).hand.filter fun id => (g0.findObject? id).any (·.name == "Hill Giant"))[1]!
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg1)) ⟨0⟩ .pay) 10
  -- Strictly greater power -> offers optional draw -> accept!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 30
  let drewOnce := handSize g2 ⟨0⟩ == 2 -- started with 2 Hill Giants, cast 1, drew 1 -> 2
  -- Cast second Hill Giant -> tied at 3 power -> NO optional draw offered!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast hg2)) ⟨0⟩ .pay) 40
  let noDrawOnTie := handSize g3 ⟨0⟩ == 1
  -- Test Selvala's stackless mana ability: {G}, {T} with greatest power 3 adds 3 mana of chosen combination
  let sel := namedPermanent g3 "Selvala, Heart of the Wilds"
  let g4 := { g3 with objects := g3.objects.map fun o =>
    if o.id == sel.id then { o with status := { o.status with summoningSick := false } } else o }
  let g5 := mustApply g4 ⟨0⟩ (.activateManaAbility sel.id 0 #[.colored .green, .colored .red, .colored .blue] #[])
  let manaOk := g5.stack.isEmpty && (g5.player ⟨0⟩).manaPool.get (.colored .blue) ≥ 1
  drewOnce && noDrawOnTie && manaOk

/-! ### `Slithermuse` (evoke + LTB choose opponent + draw difference) -/

#guard
  -- Player 0 has 1 card (Slithermuse) in hand; Opponent has 4 cards in hand.
  -- Cast Slithermuse for evoke {3}{U} -> enters, sacrificed, LTB chooses opponent -> draws 4 - 0 = 4 cards!
  let g0 := addToHand (addToHand (addToHand (addToHand
    (everyColor (addToHand eccCardMain slithermuse ⟨0⟩) ⟨0⟩ 6)
    plains ⟨1⟩) plains ⟨1⟩) plains ⟨1⟩) plains ⟨1⟩
  let sm := handCardNamed g0 ⟨0⟩ "Slithermuse"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  !onBattlefield g2 "Slithermuse" && inGraveyard g2 ⟨0⟩ "Slithermuse" && handSize g2 ⟨0⟩ == 4

/-! ### `The Scorpion God` (draw 1 on `-1 / -1` death + end-step return only if still in graveyard) -/

#guard
  -- Put two -1/-1 counters on Grizzly Bears (2/2 -> dies to 0 toughness) with The Scorpion God out -> draw 1 card (not 2!).
  let g0 := addPermanent (addPermanent eccCardMain theScorpionGod ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .minusOneMinusOne 2
  let g2 := Idle.settle (g1.checkSBA) 40
  let drewExactlyOne := handSize g2 ⟨0⟩ == 1
  -- Now kill The Scorpion God (move to graveyard) -> delayed trigger returns it at beginning of next end step!
  let sg := namedPermanent g2 "The Scorpion God"
  let g3 := Idle.settle (g2.destroyPermanent sg) 40
  let inGyNow := inGraveyard g3 ⟨0⟩ "The Scorpion God"
  let g4 := Idle.settle (skipTo g3 .end 80) 40
  let returnedAtEnd := inHand g4 ⟨0⟩ "The Scorpion God" && !inGraveyard g4 ⟨0⟩ "The Scorpion God"
  -- Branch B: if Scorpion God is exiled from graveyard before end step, it stays in exile!
  let sgGy := namedGraveyardCard g3 ⟨0⟩ "The Scorpion God"
  let (gB1, _) := g3.move sgGy.id .exile none
  let gB2 := Idle.settle (skipTo gB1 .end 80) 40
  let stayedExiled := inExile gB2 "The Scorpion God" && !inHand gB2 ⟨0⟩ "The Scorpion God"
  drewExactlyOne && inGyNow && returnedAtEnd && stayedExiled

/-! ### `Black Sun's Zenith` (shuffles itself into library instead of going to graveyard) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eccCardMain crawWurm ⟨1⟩ ⟨1⟩) blackSunsZenith ⟨0⟩) ⟨0⟩ 6
  let bsz := handCardNamed g0 ⟨0⟩ "Black Sun's Zenith"
  let libBefore := (g0.player ⟨0⟩).library.size
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  (namedPermanent g1 "Craw Wurm").status.minusOneMinusOne == 2 &&
    !inGraveyard g1 ⟨0⟩ "Black Sun's Zenith" &&
    (g1.player ⟨0⟩).library.size == libBefore + 1

/-! ### `Riveteers Overlook` (ETB sacrifice + reflexive trigger skipped if sacrifice fails) -/

#guard
  -- Normal play: enters, sacrifices itself, reflexive trigger searches for a basic Swamp/Mountain/Forest
  -- onto battlefield tapped and gains 1 life!
  let g0 := addToLibraryTop (addToHand eccCardMain riveteersOverlook ⟨0⟩) swamp ⟨0⟩
  let ro := handCardNamed g0 ⟨0⟩ "Riveteers Overlook"
  let g1 := mustApply g0 ⟨0⟩ (.playLand ro.id)
  let g2 := Idle.settle g1 40
  let normalOk := inGraveyard g2 ⟨0⟩ "Riveteers Overlook" && life g2 ⟨0⟩ == 21
  -- Failure case: remove Riveteers Overlook from battlefield while ETB trigger is on stack ->
  -- sacrifice fails, so reflexive "When you do" trigger does NOT fire (no life gain, no search)!
  let gB1 := mustApply g0 ⟨0⟩ (.playLand ro.id)
  let roBf := namedPermanent gB1 "Riveteers Overlook"
  let (gB2, _) := gB1.move roBf.id .exile none
  let gB3 := Idle.settle gB2 40
  let failedSacNoTrigger := inExile gB3 "Riveteers Overlook" && life gB3 ⟨0⟩ == 20
  normalOk && failedSacNoTrigger

/-! ### `Fire Covenant` (pay X life + divided damage; X = 0 allows 0 targets) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eccCardMain grizzlyBears ⟨1⟩ ⟨1⟩) fireCovenant ⟨0⟩) ⟨0⟩ 5
  let fc := handCardNamed g0 ⟨0⟩ "Fire Covenant"
  let bears := namedPermanent g0 "Grizzly Bears"
  -- Branch A: X = 2 -> pay 2 life, deal 2 damage to Grizzly Bears (destroying it)
  let gA := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.divideDamage #[(.permanent bears.id, 2)])) ⟨0⟩ .pay) 40
  let branchAOk := life gA ⟨0⟩ == 18 && !onBattlefield gA "Grizzly Bears"
  -- Branch B: X = 0 -> 0 targets, 0 life paid, resolves cleanly
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ (.divideDamage #[])) ⟨0⟩ .pay) 40
  let branchBOk := life gB ⟨0⟩ == 20 && onBattlefield gB "Grizzly Bears"
  branchAOk && branchBOk

/-! ### `Fertile Ground` (stackless CR 605.1b triggered mana ability) -/

#guard
  let g0 := addPermanent eccCardMain forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  let g1 := addAttachedAura g0 fertileGround f ⟨0⟩ ⟨0⟩
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana f.id (.colored .green))
  -- Stackless triggered mana ability adds extra mana (default/choice or auto) without using the stack!
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => mustApply g2 ⟨0⟩ (.chooseMode 2) -- black
    | _ => g2
  g3.stack.isEmpty && (g3.player ⟨0⟩).manaPool.total == 2

/-! ### `Kodama's Reach` (searching for 1 basic land puts it onto battlefield tapped) -/

#guard
  let g0 := addToLibraryTop (everyColor (addToHand eccCardMain kodamasReach ⟨0⟩) ⟨0⟩ 5) mountain ⟨0⟩
  let kr := handCardNamed g0 ⟨0⟩ "Kodama's Reach"
  let mtnId := ((g0.player ⟨0⟩).library.back?).getD ⟨0⟩
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast kr.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtnId])) 40
  onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped

/-! ### `Necroskitter` (opponent's creature with `-1 / -1` counter returns under your control clean) -/

#guard
  let g0 := addPermanent (addPermanent eccCardMain necroskitter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .minusOneMinusOne 2
  let g2 := passUntilPending (g1.checkSBA) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let bearsBack := namedPermanent g3 "Grizzly Bears"
  onBattlefield g3 "Grizzly Bears" && g3.controllerOf bearsBack == some ⟨0⟩ &&
    bearsBack.status.minusOneMinusOne == 0

/-! ### `Realmwalker` (cast creature of chosen type from top of library) -/

#guard
  let g0 := everyColor (addToLibraryTop (addToHand eccCardMain realmwalker ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let rw := handCardNamed g0 ⟨0⟩ "Realmwalker"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast rw.id)) ⟨0⟩ .pay) 10
  -- Choose "Bear" as Realmwalker enters
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Bear")) 40
  let topBearId := ((g2.player ⟨0⟩).library.back?).getD ⟨0⟩
  let canSeeTop := g2.canLookAtLibraryTop ⟨0⟩
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast topBearId)) ⟨0⟩ .pay) 40
  canSeeTop && onBattlefield g3 "Grizzly Bears"

end Mtg.Engine.Tests.LorwynEclipsedCommander
end

/-! ## Consolidated from `AvatarTheLastAirbenderExtra.lean` -/

section
/-!
# Avatar: The Last Airbender Extra (TLE) card & mechanic smoke tests

Live `Game` checks exercising new mechanics and signature cards introduced in TLE:
- **Mentor** (CR 702.134a–b; `Iroh, Dragon of the West`): attacking alongside a
  lesser-power creature puts a `+1/+1` counter on it; equal/greater power is not
  a legal target; LKI (CR 608.2h) still puts a counter when the Mentor creature
  leaves before resolution; pumping target to equal/greater power fizzles it.
- **`Diaochan, Artful Beauty`** (`TargetSlot.chooser?`, CR 601.2c): controller
  chooses target 0, opponent is prompted to choose target 1 with hexproof
  evaluated relative to Diaochan's controller, and activation is restricted to
  controller's turn before attackers are declared.
- **`Empty City Ruse`** (`TurnOp.skipPhaseNextTurn`, CR 614.10): target opponent
  skips all combat phases of their next turn (going straight from precombat main
  to postcombat main) and resumes normal combat on the following turn.
- **`Taunting Challenge`** (`StaticCombatRule.mustBeBlockedByAll`, CR 509.1c):
  forces every able defender to block the target attacker; partial blocks fail
  CR 509.1c validation and `Agent.choose` obeys all requirements automatically.
- **`Tectonic Split`** (dynamic mandatory sacrifice additional cost, CR 601.2b/g/h):
  sacrifices half of controlled lands rounded up while allowing those lands to
  tap for mana during CR 601.2g before being sacrificed in CR 601.2h.
- **`Animal Attendant`** (`SpellRiderSpec.entersWithPlusOneCountersIf`, CR 106.6):
  spending its mana on a non-Human creature spell grants an extra `+1/+1` counter,
  while spending it on a Human creature spell does not.
- **`Rites of Flourishing`**: grants an additional land play on EVERY player's
  turn, not just its controller's turn.
- **`Reckless Blaze`**: deals 5 damage to each creature and adds `{R}` whenever
  a creature you control dealt damage that way dies this turn.
-/

namespace Mtg.Engine.Tests.AvatarTheLastAirbenderExtra

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle (mustApply g g.priority .pass) n

private def readyCreatures (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ### Mentor (CR 702.134a–b) — `Iroh, Dragon of the West` -/

#guard
  -- Iroh (4/4 Haste, Mentor) attacks alongside Grizzly Bears (2/2) -> Mentor targets Bears -> Bears becomes 3/3!
  let g0 := readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
  let bearsAfter := namedPermanent g3 "Grizzly Bears"
  bearsAfter.status.plusOnePlusOne == 1 && g3.power bearsAfter == 3

#guard
  -- Mentor LKI (CR 702.134a / 608.2h): Iroh (4/4) attacks with Bears (2/2); after targeting Bears,
  -- Iroh leaves the battlefield before Mentor resolves -> still uses Iroh's LKI power (4 > 2) and puts counter!
  let g0 := readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  -- Remove Iroh before Mentor trigger resolves!
  let g4 := Idle.settle (g3.move iroh.id (.graveyard ⟨0⟩) none).1 40
  !onBattlefield g4 "Iroh, Dragon of the West" &&
    (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 1

#guard
  -- Mentor legality check on resolution: pumping Bears (2/2) with Giant Growth (+3/+3 -> 5/5)
  -- before Mentor resolves makes Bears an illegal target (5 is not < 4) -> no counter put!
  let g0 := addToHand (readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)) giantGrowth ⟨0⟩
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := withMana (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .green 1
  let gg := handCardNamed g3 ⟨0⟩ "Giant Growth"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast gg.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 0

/-! ### `Diaochan, Artful Beauty` (`TargetSlot.chooser?` & pre-attackers restriction) -/

private def hexproofCreature : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

#guard
  -- Player 0 activates Diaochan -> Player 0 chooses target 0 (Hill Giant); then Player 1 is prompted
  -- to choose target 1! Legality uses Diaochan's controller (Player 0), so Player 1 CAN choose
  -- Player 0's Hexproof Bear (and CANNOT choose Player 1's Hexproof Bear)!
  let g0 := readyCreatures (addPermanent (addPermanent (addPermanent (addPermanent tleCardMain
    diaochanArtfulBeauty ⟨0⟩ ⟨0⟩) hexproofCreature ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) hexproofCreature ⟨1⟩ ⟨1⟩)
  let diao := namedPermanent g0 "Diaochan, Artful Beauty"
  let p0Hex := (g0.battlefield.find? (fun o => g0.name o == "Hexproof Bear" && g0.controlledBy o ⟨0⟩)).get!
  let p1Hex := (g0.battlefield.find? (fun o => g0.name o == "Hexproof Bear" && g0.controlledBy o ⟨1⟩)).get!
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.activate diao.id 0)
  -- Target 0: Player 0 chooses Hill Giant -> prompts Player 1 for target 1!
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let oppPrompted := g2.pending == .chooseTargets ⟨1⟩
  let oppCantPickOwnHex := isErrTle (g2.apply ⟨1⟩ (.target (.permanent p1Hex.id)))
  -- Player 1 chooses Player 0's Hexproof Bear -> legal because hexproof is checked vs Player 0!
  -- Because {T} has no mana cost, activation auto-completes onto the stack right after target 1!
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.target (.permanent p0Hex.id))) 40
  oppPrompted && oppCantPickOwnHex &&
    !onBattlefield g3 "Hill Giant" &&
    !(g3.battlefield.any (·.id == p0Hex.id)) &&
    (g3.battlefield.any (·.id == p1Hex.id))

/-! ### `Empty City Ruse` (`TurnOp.skipPhaseNextTurn`, CR 614.10) -/

#guard
  -- Player 0 casts Empty City Ruse targeting Player 1 -> Player 1's next turn skips combat
  -- (goes straight from precombatMain to postcombatMain with no declareAttackers)!
  let g0 := withMana (addToHand (readyCreatures (addPermanent tleCardMain grizzlyBears ⟨1⟩ ⟨1⟩))
    emptyCityRuse ⟨0⟩) ⟨0⟩ .white 1
  let ecr := handCardNamed g0 ⟨0⟩ "Empty City Ruse"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ecr.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  -- Advance to Player 1's precombat main
  let g2 := skipTo (passBoth g1) .precombatMain 120
  let p1Main := g2.activePlayer == ⟨1⟩ && g2.step == .precombatMain
  -- Pass both players in precombat main -> skips combat straight to postcombatMain!
  let g3 := passBoth g2
  let skippedCombat := g3.activePlayer == ⟨1⟩ && g3.step == .postcombatMain
  -- On Player 1's SUBSEQUENT turn, combat is NOT skipped!
  let g4 := skipTo (passBoth (skipTo (passBoth g3) .precombatMain 120)) .precombatMain 120
  let g5 := passBoth g4
  p1Main && skippedCombat && g5.activePlayer == ⟨1⟩ && g5.step == .beginningOfCombat

/-! ### `Taunting Challenge` (`StaticCombatRule.mustBeBlockedByAll`, CR 509.1c) -/

#guard
  -- Cast Taunting Challenge on Grizzly Bears -> both of Player 1's untapped creatures MUST block it!
  -- Declaring 0 or only 1 blocker fails CR 509.1c; Agent.choose assigns both; declaring both succeeds!
  let g0 := withMana (addToHand (readyCreatures (addPermanent (addPermanent (addPermanent tleCardMain
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩))
    tauntingChallenge ⟨0⟩) ⟨0⟩ .green 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let ogre := namedPermanent g0 "Gray Ogre"
  let tc := handCardNamed g0 ⟨0⟩ "Taunting Challenge"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tc.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := skipToPending (mustApply g2 ⟨0⟩ (.declareAttackers #[bears.id] (some ⟨1⟩) #[] #[] #[])) .declareBlockers 40
  let errZero := isErrTle (g3.apply ⟨1⟩ (.declareBlockers #[]))
  let errOne := isErrTle (g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id)]))
  let agentOk :=
    match Agent.choose g3 ⟨1⟩ with
    | some (.declareBlockers asgns) => asgns.size == 2
    | _ => false
  let okBoth :=
    match g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id), (ogre.id, bears.id)]) with
    | .ok _ => true
    | .error _ => false
  errZero && errOne && agentOk && okBoth

/-! ### `Tectonic Split` (dynamic mandatory sacrifice additional cost) -/

#guard
  -- Control 3 Forests -> Tectonic Split ({4}{G}{G}) requires sacrificing ceil(3/2) = 2 lands!
  -- Can still tap those lands for {G}{G} during CR 601.2g before sacrificing them in CR 601.2h!
  let g0 := withMana (addToHand (addPermanent (addPermanent (addPermanent tleCardMain
    forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
    tectonicSplit ⟨0⟩) ⟨0⟩ .green 4
  let fs := g0.battlefield.filter (fun o => g0.name o == "Forest" && g0.controlledBy o ⟨0⟩)
  let ts := handCardNamed g0 ⟨0⟩ "Tectonic Split"
  let g1 := mustApply g0 ⟨0⟩ (.cast ts.id)
  -- Choose 2 of the 3 Forests to sacrifice
  let f0 := fs[0]!; let f1 := fs[1]!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[f0.id, f1.id])
  -- Tap f0 and f1 for {G}{G} during CR 601.2g (reaching {4}{G}{G} total!)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.tapForMana f0.id (.colored .green))) ⟨0⟩ (.tapForMana f1.id (.colored .green))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let fsAfter := g4.battlefield.filter (fun o => g4.name o == "Forest" && g4.controlledBy o ⟨0⟩)
  fsAfter.size == 1 && onBattlefield g4 "Tectonic Split"

/-! ### `Animal Attendant` (`SpellRiderSpec.entersWithPlusOneCountersIf`) -/

#guard
  -- Tap Animal Attendant for {G} -> spend on Grizzly Bears (non-Human creature) -> enters with +1/+1 counter!
  -- Spending Animal Attendant's {W} on Sokka, Swordmaster (Human creature) -> 0 +1/+1 counters!
  let g0 := readyCreatures (addToHand (addPermanent tleCardMain animalAttendant ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩)
  let aa := namedPermanent g0 "Animal Attendant"
  let g1 := withMana (mustApply g0 ⟨0⟩ (.activateManaAbility aa.id 0 #[.colored .green])) ⟨0⟩ .green 1
  let bCard := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bCard.id)) ⟨0⟩ .pay) 40
  let nonHumanGotCounter := (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 1
  -- Human creature (Sokka, Swordmaster):
  let gH0 := readyCreatures (addToHand (addPermanent tleCardMain animalAttendant ⟨0⟩ ⟨0⟩)
    sokkaSwordmaster ⟨0⟩)
  let aaH := namedPermanent gH0 "Animal Attendant"
  let gH1 := withMana (mustApply gH0 ⟨0⟩ (.activateManaAbility aaH.id 0 #[.colored .white])) ⟨0⟩ .white 2
  let sokkaCard := handCardNamed gH1 ⟨0⟩ "Sokka, Swordmaster"
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨0⟩ (.cast sokkaCard.id)) ⟨0⟩ .pay) 40
  nonHumanGotCounter && (namedPermanent gH2 "Sokka, Swordmaster").status.plusOnePlusOne == 0

/-! ### `Rites of Flourishing` (extra land play on opponent's turn too!) -/

#guard
  -- Player 0 controls Rites of Flourishing -> on Player 1's turn, Player 1 can play TWO lands!
  let g0 := addPermanent tleCardMain ritesOfFlourishing ⟨0⟩ ⟨0⟩
  let g1 := skipTo (passBoth g0) .precombatMain 120 -- Player 1's turn!
  let g1 := addToHand (addToHand g1 forest ⟨1⟩) forest ⟨1⟩
  let f1 := handCardNamed g1 ⟨1⟩ "Forest"
  let g2 := Idle.settle (mustApply g1 ⟨1⟩ (.playLand f1.id)) 10
  let f2 := handCardNamed g2 ⟨1⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.playLand f2.id)) 10
  (g3.battlefield.filter (fun o => g3.name o == "Forest" && g3.controlledBy o ⟨1⟩)).size == 2

/-! ### `Reckless Blaze` (5 damage to each creature + delayed trigger adds {R} when your damaged creature dies) -/

#guard
  -- Cast Reckless Blaze ({3}{R}{R}, 5 damage to each creature) with own Grizzly Bears (2/2) and
  -- opponent's Hill Giant (3/3): both die, and delayed trigger adds {R} for YOUR creature only!
  let g0 := withMana (addToHand (addPermanent (addPermanent tleCardMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) recklessBlaze ⟨0⟩) ⟨0⟩ .red 5
  let rb := handCardNamed g0 ⟨0⟩ "Reckless Blaze"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rb.id)) ⟨0⟩ .pay) 40
  let redAdded := ((g1.findPlayer? ⟨0⟩).map (·.manaPool.red)).getD 0
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" && redAdded == 1

end Mtg.Engine.Tests.AvatarTheLastAirbenderExtra
end

/-! ## Consolidated from `EdgeOfEternities.lean` -/

section
/-!
# Edge of Eternities (EOE) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising EOE mechanics and signature cards:
- **Warp (CR 702.185a–c / 608.3g)**: hand warp casting, sorcery-speed timing
  guards, `{X}` warp (`Broodguard Elite`), end-step exile delayed trigger and
  same-turn vs. later-turn exile casting (`Bygone Colossus`), leaving before
  end step (no exile / no exile cast permission), static hand warp grants and
  multi-cost selection (`Tannuk, Steadfast Second`), graveyard warp
  (`Timeline Culler`), `warpPaid` checks (`Full Bore`), and targeting exiled
  cards with warp (`Blade of the Swarm`).
- **Void (CR 207.2c ability word; CR 702.185c for `"a spell was warped this turn"`)**:
  printed nonland-permanent-left-the-battlefield condition vs. land leaving
  battlefield, warped spell satisfying CR 702.185c even when countered, and
  intervening-if non-trigger guards (`Decode Transmissions`, `Elegy Acolyte`,
  `Alpharael, Stonechosen`).
- **Devour land (CR 702.82c)**: `Famished Worldsire` sacrificing 0 or multiple
  lands for `3 × N` `+1/+1` counters.
- **Batch draw replacement**: `Quantum Riddler` with `handSize ≤ 1` vs. `≥ 2`,
  applying once to multi-card draws before per-card replacements without
  re-applying.
- **First-token-each-turn copy replacement**: `Moonlit Meditation` optional
  copy, decline lock, prior-token lock, legendary copies, and non-creature/non-
  artifact tokens.
- **Combat-only unpreventable damage**: `Frenzied Baloth` defeating combat
  prevention and CR 702.16e protection while preserving noncombat prevention,
  plus uncounterable creature spells.
- **Toughness stationing**: `Tapestry Warden` on both Spacecraft and Planets,
  LKI toughness when tapped creature leaves, falling back to power if Tapestry
  Warden leaves, and preserving real power for power-based effects.
- **The Dominion Bracelet**: locked cost reduction including `+1/+1`, exiling
  the Bracelet rather than the equipped creature, and controlling target
  opponent on their next actual turn.
- **Close Encounter**: choosing a battlefield creature (live and LKI power) or
  a warped creature card in exile, and uncastability with zero candidates.
- **Lightstall Inquisitor**, **Kav Landseeker** (next-turn end-step sacrifice +
  Exalted Sunborn extra token), **Singularity Rupture** (0 targets & asymmetric
  per-player library halving), **Secluded Starforge** (`Tap X untapped
  artifacts`), **Possibility Technician** (persistent Kavu-gated exile
  permission), **Weftwalking** (any-player active-turn first spell free),
  **Sothera, the Supervoid**, **Xu-Ifit, Osteoharmonist**, **Cryoshatter**,
  **Astelli Reclaimer**, **Mm'menon, the Right Hand**, and **Synthesizer
  Labship** / **Tezzeret, Cruel Captain** Layer-7b animation timestamps.
-/

namespace Mtg.Engine.Tests.EdgeOfEternities

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def libraryObjs (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (fun o => o.zone == .library p)

private def chooseDevourDone (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    let idx := (choices.findIdx? fun c =>
      match c.kind with | .devourDone _ => true | _ => false).getD (choices.size - 1)
    mustApply g p (.chooseMode idx)
  | _ => g

private def chooseDevourSac (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    let idx := (choices.findIdx? fun c =>
      match c.kind with | .devourSacrifice _ sid => sid == id | _ => false).getD 0
    mustApply g p (.chooseMode idx)
  | _ => g

private def thoughtReflectionDef : CardDef :=
  fromOracle [
    "Thought Reflection",
    "{4}{U}{U}{U}",
    "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]

private def fogDef : CardDef :=
  fromOracle [
    "Fog",
    "{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def preventAllDmgDef : CardDef :=
  fromOracle [
    "Safe Passage Test",
    "{W}",
    "Instant",
    "Prevent all damage that would be dealt to you and creatures you control this turn."
  ]

private def proGreenKnight : CardDef :=
  fromOracle [
    "Pro-Green Knight",
    "{W}{W}",
    "Creature — Knight",
    "2/2",
    "Protection from green"
  ]

private def counterspellDef : CardDef :=
  fromOracle [
    "Counterspell",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def zeroFourWall : CardDef :=
  fromOracle [
    "Test Wall",
    "{1}{W}",
    "Creature — Wall",
    "0/4"
  ]

private def kavuAlly : CardDef :=
  fromOracle [
    "Test Kavu",
    "{1}{R}",
    "Creature — Kavu",
    "2/2"
  ]

private def makeRoleSpell : CardDef :=
  fromOracle [
    "Make Role",
    "{U}",
    "Sorcery",
    "Create a Monster Role token attached to target creature you control."
  ]

private def legendaryBear : CardDef :=
  fromOracle [
    "Legend Bear",
    "{1}{G}",
    "Legendary Creature — Bear",
    "2/2"
  ]

/-! ### 1. Warp core lifecycle: hand warp cast, end-step exile, same-turn lock, later-turn cast -/

#guard
  -- Cast Bygone Colossus ({9}, 9/9, Warp {3}) for its warp cost {3}.
  let g0 := withRedMana (addToHand eoeMain bygoneColossus ⟨0⟩) ⟨0⟩ 3
  let col := handCardNamed g0 ⟨0⟩ "Bygone Colossus"
  -- Propose cast -> choose Warp alternative cost (.announceAlternativeCast true) -> pay {3}
  let g1 := mustApply g0 ⟨0⟩ (.cast col.id)
  let askedWarp := g1.pending == .chooseAlternativeCast ⟨0⟩ .warp
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let enteredBf := onBattlefield g3 "Bygone Colossus"
  -- Advance to end step -> delayed warp trigger exiles Bygone Colossus!
  let g4 := skipTo g3 .end 40
  let g5 := Idle.settle g4 40
  let exiledAtEnd := !onBattlefield g5 "Bygone Colossus" && inExile g5 "Bygone Colossus"
  let exObj := (g5.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let hasWarpedTurn := exObj.status.warpedTurn == some g5.turnNumber
  -- Same turn: cannot cast from exile (even with 9 mana and instant timing wouldn't allow, check mayPlay)
  let cantCastSameTurn := !g5.mayPlay ⟨0⟩ exObj
  -- Next turn (player 0's next main phase) with 9 mana: CAN cast from exile for normal mana cost {9}!
  let g6 := withRedMana (advanceToPlayerMain g5 ⟨0⟩) ⟨0⟩ 9
  let exObj6 := (g6.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let canCastLaterTurn := g6.mayPlay ⟨0⟩ exObj6 && g6.canCastFrontFace ⟨0⟩ exObj6
  let g7 := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.cast exObj6.id)) ⟨0⟩ .pay) 40
  let recastFromExile := onBattlefield g7 "Bygone Colossus"
  -- Casting normally from exile does NOT exile it at the next end step!
  let g8 := Idle.settle (skipTo g7 .end 40) 40
  let staysOnBfAfterNormalCast := onBattlefield g8 "Bygone Colossus"
  askedWarp && enteredBf && exiledAtEnd && hasWarpedTurn && cantCastSameTurn &&
    canCastLaterTurn && recastFromExile && staysOnBfAfterNormalCast

/-! ### 2. Warp timing restriction & leaving battlefield before end step (Rulings 5207, 5212) -/

#guard
  -- 5207: Creature with warp cannot be warped during opponent's turn or while stack is nonempty.
  let gOpp := withRedMana (addToHand (advanceToPlayerMain eoeMain ⟨1⟩) bygoneColossus ⟨0⟩) ⟨0⟩ 3
  let colOpp := handCardNamed gOpp ⟨0⟩ "Bygone Colossus"
  let blockedOnOppTurn := isErr (gOpp.apply ⟨0⟩ (.cast colOpp.id))
  -- 5212: If a warped permanent is exiled/destroyed before end step, it stays where it is
  -- and cannot be cast from exile on a later turn.
  let g0 := everyColor (addToHand (addToHand eoeMain bygoneColossus ⟨0⟩) allFatesStalker ⟨0⟩) ⟨0⟩ 8
  let col := handCardNamed g0 ⟨0⟩ "Bygone Colossus"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast col.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  -- Destroy Bygone Colossus before end step -> goes to graveyard; end step trigger does nothing
  let colBf := namedPermanent g1 "Bygone Colossus"
  let g2 := Idle.settle (g1.destroyPermanent colBf) 40
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let stayedInGy := inGraveyard g3 ⟨0⟩ "Bygone Colossus" && !inExile g3 "Bygone Colossus"
  -- Also test exiling by another effect (not warp delayed trigger) -> NOT castable next turn!
  let (gEx0, _) := g1.move colBf.id .exile none
  let gEx1 := Idle.settle (skipTo gEx0 .end 40) 40
  let gEx2 := withRedMana (advanceToPlayerMain gEx1 ⟨0⟩) ⟨0⟩ 9
  let exCard := (gEx2.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let notCastableIfExiledOtherWay := !gEx2.mayPlay ⟨0⟩ exCard && exCard.status.warpedTurn.isNone
  blockedOnOppTurn && stayedInGy && notCastableIfExiledOtherWay

/-! ### 3. Warp with `{X}` (`Broodguard Elite`) + `Full Bore` `warpPaid` + `Blade of the Swarm` -/

#guard
  -- Broodguard Elite warped for {X}{G} with X = 3 enters with 3 +1/+1 counters.
  let g0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) broodguardElite ⟨0⟩) fullBore ⟨0⟩) ⟨0⟩ 8
  let be := handCardNamed g0 ⟨0⟩ "Broodguard Elite"
  -- Broodguard Elite has {X} in its mana cost: choose X = 3 first, then accept Warp {X}{G}!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseX 3)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let got3Counters := counters g2 "Broodguard Elite" == 3
  -- Cast Full Bore on warped Broodguard Elite -> gets +3/+2, trample, haste!
  let fb := handCardNamed g2 ⟨0⟩ "Full Bore"
  let beBf := namedPermanent g2 "Broodguard Elite"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ fb.id (.permanent beBf.id)) ⟨0⟩ .pay) 40
  let be3 := namedPermanent g3 "Broodguard Elite"
  let fullBoreWarpedBonus := g3.power be3 == 6 && g3.toughness be3 == 5 &&
    g3.hasSimpleKeyword be3 .trample && g3.hasSimpleKeyword be3 .haste
  -- Compare Full Bore on non-warped Grizzly Bears -> +3/+2 only, NO trample/haste!
  let bearsBf := namedPermanent g2 "Grizzly Bears"
  let gB := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ fb.id (.permanent bearsBf.id)) ⟨0⟩ .pay) 40
  let bearsB := namedPermanent gB "Grizzly Bears"
  let fullBoreNormalNoBonus := gB.power bearsB == 5 && gB.toughness bearsB == 4 &&
    !gB.hasSimpleKeyword bearsB .trample && !gB.hasSimpleKeyword bearsB .haste
  -- End step exiles Broodguard Elite; its LTB puts 3 +1/+1 counters on Grizzly Bears!
  let g4 := skipTo g2 .end 40
  let g5 := passBoth g4
  let bears4 := namedPermanent g5 "Grizzly Bears"
  let g6 := match g5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g5 ⟨0⟩ (.target (.permanent bears4.id))) 40
    | _ => Idle.settle g5 40
  let transferredToBears := counters g6 "Grizzly Bears" == 3 && inExile g6 "Broodguard Elite"
  -- Blade of the Swarm mode 2 puts exiled card with warp (even if exiled by non-warp effect) on bottom of library!
  let gSw0 := everyColor (addToHand (addToHand eoeMain bladeOfTheSwarm ⟨0⟩) bygoneColossus ⟨1⟩) ⟨0⟩ 6
  let col1 := handCardNamed gSw0 ⟨1⟩ "Bygone Colossus"
  let (gSw1, _) := gSw0.move col1.id .exile none
  let colEx := (gSw1.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let bs := handCardNamed gSw1 ⟨0⟩ "Blade of the Swarm"
  let gSw2 := passBoth (mustApply (mustApply gSw1 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay)
  let gSw3 := mustApply gSw2 ⟨0⟩ (.chooseMode 1)
  let gSw4 := Idle.settle (mustApply gSw3 ⟨0⟩ (.target (.card colEx.id))) 40
  let bladeBottomed := !inExile gSw4 "Bygone Colossus" &&
    (libraryObjs gSw4 ⟨1⟩).any (fun o => o.name == "Bygone Colossus")
  got3Counters && fullBoreWarpedBonus && fullBoreNormalNoBonus && transferredToBears && bladeBottomed

/-! ### 4. Static Warp grant (`Tannuk, Steadfast Second`) + multi-warp choice + Graveyard Warp (`Timeline Culler`) -/

#guard
  -- Tannuk grants Warp {2}{R} to artifacts and red creatures in hand.
  -- 1) Artifact without printed warp (Chrome Companion {2}): Tannuk lets it warp for {2}{R}!
  let g0 := everyColor (addToHand (addPermanent eoeMain tannukSteadfastSecond ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩) ⟨0⟩ 6
  let cc := handCardNamed g0 ⟨0⟩ "Chrome Companion"
  let g1 := mustApply g0 ⟨0⟩ (.cast cc.id)
  let tannukOfferedWarp := g1.pending == .chooseAlternativeCast ⟨0⟩ .warp
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let tannukWarpedExiled := inExile g3 "Chrome Companion"
  -- 2) Red creature WITH printed warp (Memorial Team Leader {3}{R}, Warp {1}{R}): choosing Warp prompts OptionChoiceKind.warpCost!
  let gM0 := everyColor (addToHand (addPermanent eoeMain tannukSteadfastSecond ⟨0⟩ ⟨0⟩) memorialTeamLeader ⟨0⟩) ⟨0⟩ 6
  let mtl := handCardNamed gM0 ⟨0⟩ "Memorial Team Leader"
  let gM1 := mustApply (mustApply gM0 ⟨0⟩ (.cast mtl.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredMultiWarp :=
    match gM1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.warpCost opts)) => opts.size == 2
    | _ => false
  -- 3) Timeline Culler ({B}{B}, Warp—{B}, Pay 2 life, may warp from graveyard)!
  let gT0 := withBlackMana (addToGraveyard eoeMain timelineCuller ⟨0⟩) ⟨0⟩ 2
  let tc := namedGraveyardCard gT0 ⟨0⟩ "Timeline Culler"
  let canWarpFromGy := gT0.mayPlay ⟨0⟩ tc && gT0.canCastFrontFace ⟨0⟩ tc
  let gT1 := Idle.settle (mustApply (mustApply gT0 ⟨0⟩ (.cast tc.id)) ⟨0⟩ .pay) 40
  let warpedFromGy := onBattlefield gT1 "Timeline Culler" && life gT1 ⟨0⟩ == 18
  let gT2 := Idle.settle (skipTo gT1 .end 40) 40
  let gyWarpExiledAtEnd := !onBattlefield gT2 "Timeline Culler" && inExile gT2 "Timeline Culler"
  tannukOfferedWarp && tannukWarpedExiled && offeredMultiWarp &&
    canWarpFromGy && warpedFromGy && gyWarpExiledAtEnd

/-! ### 5. Void: nonland departure, land non-trigger, countered warped spell, intervening-if -/

#guard
  -- 1) Neither nonland left nor warped -> Decode Transmissions causes controller to lose 2 life (not opp).
  let g0 := everyColor (addToHand eoeMain decodeTransmissions ⟨0⟩) ⟨0⟩ 6
  let dt0 := handCardNamed g0 ⟨0⟩ "Decode Transmissions"
  let gNoVoid := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt0.id)) ⟨0⟩ .pay) 40
  let noVoidSelfLoss := life gNoVoid ⟨0⟩ == 18 && life gNoVoid ⟨1⟩ == 20
  -- 2) Land leaving battlefield does NOT trigger Void!
  let gLand0 := addPermanent g0 forest ⟨0⟩ ⟨0⟩
  let gLand1 := gLand0.destroyPermanent (namedPermanent gLand0 "Forest")
  let dtL := handCardNamed gLand1 ⟨0⟩ "Decode Transmissions"
  let gLand2 := Idle.settle (mustApply (mustApply gLand1 ⟨0⟩ (.cast dtL.id)) ⟨0⟩ .pay) 40
  let landDidNotVoid := life gLand2 ⟨0⟩ == 18 && life gLand2 ⟨1⟩ == 20
  -- 3) Nonland permanent leaving battlefield DOES fulfill Void -> each opponent loses 2 life!
  let gNL0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gNL1 := gNL0.destroyPermanent (namedPermanent gNL0 "Grizzly Bears")
  let dtNL := handCardNamed gNL1 ⟨0⟩ "Decode Transmissions"
  let gNL2 := Idle.settle (mustApply (mustApply gNL1 ⟨0⟩ (.cast dtNL.id)) ⟨0⟩ .pay) 40
  let nonlandFulfilledVoid := life gNL2 ⟨0⟩ == 20 && life gNL2 ⟨1⟩ == 18
  -- 4) Countered warped spell STILL fulfills Void (Ruling 5158)!
  let gW0 := everyColor (everyColor (addToHand (addToHand (addToHand eoeMain bygoneColossus ⟨0⟩) decodeTransmissions ⟨0⟩) counterspellDef ⟨1⟩) ⟨0⟩ 8) ⟨1⟩ 4
  let colW := handCardNamed gW0 ⟨0⟩ "Bygone Colossus"
  let gW1 := mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast colW.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let stackSpellId := gW1.stack[0]!.objectId
  -- Pass priority to player 1, who counters the warped Bygone Colossus!
  let gW2 := mustApply gW1 ⟨0⟩ .pass
  let cs := handCardNamed gW2 ⟨1⟩ "Counterspell"
  let gW3 := Idle.settle (mustApply (proposeTargeted gW2 ⟨1⟩ cs.id (.card stackSpellId)) ⟨1⟩ .pay) 40
  let wasCountered := inGraveyard gW3 ⟨0⟩ "Bygone Colossus" && !onBattlefield gW3 "Bygone Colossus"
  let dtW := handCardNamed gW3 ⟨0⟩ "Decode Transmissions"
  let gW4 := Idle.settle (mustApply (mustApply gW3 ⟨0⟩ (.cast dtW.id)) ⟨0⟩ .pay) 40
  let counteredWarpFulfilledVoid := wasCountered && life gW4 ⟨0⟩ == 20 && life gW4 ⟨1⟩ == 18
  -- 5) Void intervening-if (Elegy Acolyte / Alpharael, Stonechosen): does NOT trigger if void not met!
  let gIv0 := addPermanent eoeMain alpharaelStonechosen ⟨0⟩ ⟨0⟩
  let alp := namedPermanent gIv0 "Alpharael, Stonechosen"
  let gIv1 := skipToPending gIv0 .declareAttackers 40
  let gIv2 := mustApply gIv1 ⟨0⟩ (.declareAttackers #[alp.id])
  let noVoidNoTrigger := gIv2.stack.isEmpty && life (Idle.settle gIv2 40) ⟨1⟩ == 20
  noVoidSelfLoss && landDidNotVoid && nonlandFulfilledVoid &&
    counteredWarpFulfilledVoid && noVoidNoTrigger

/-! ### 6. Devour land 3 (`Famished Worldsire`, CR 702.82c, Rulings 5116, 5290) -/

#guard
  let g0 := everyColor (addPermanent (addPermanent (addToHand eoeMain famishedWorldsire ⟨0⟩) forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let fw := handCardNamed g0 ⟨0⟩ "Famished Worldsire"
  let fId := (namedPermanent g0 "Forest").id
  let mId := (namedPermanent g0 "Mountain").id
  -- Branch A: Sacrifice 0 lands -> enters with 0 +1/+1 counters (0/0 -> dies to SBA; lands stay!) (Ruling 5290)
  let gA1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fw.id)) ⟨0⟩ .pay)
  let gA2 := Idle.settle (chooseDevourDone gA1 ⟨0⟩) 40
  let zeroSacOk := inGraveyard gA2 ⟨0⟩ "Famished Worldsire" &&
    onBattlefield gA2 "Forest" && onBattlefield gA2 "Mountain"
  -- Branch B: Sacrifice 2 lands -> enters with 6 +1/+1 counters (9/9) (Ruling 5116)
  let gB1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fw.id)) ⟨0⟩ .pay)
  let gB2 := chooseDevourSac (chooseDevourSac gB1 ⟨0⟩ fId) ⟨0⟩ mId
  let gB3 := Idle.settle (chooseDevourDone gB2 ⟨0⟩) 40
  let twoSacOk := onBattlefield gB3 "Famished Worldsire" &&
    counters gB3 "Famished Worldsire" == 6 && inGraveyard gB3 ⟨0⟩ "Forest" && inGraveyard gB3 ⟨0⟩ "Mountain"
  zeroSacOk && twoSacOk

/-! ### 7. Quantum Riddler batch draw replacement + Thought Reflection ordering (Rulings 5169, 5225, 5234) -/

#guard
  -- Setup library with plenty of cards
  let gBase := addPermanent (everyColor eoeMain ⟨0⟩ 6) quantumRiddler ⟨0⟩ ⟨0⟩
  -- 1) Hand size 0, cast Decode Transmissions (draw 2) -> draws 3 instead of 2 (Ruling 5169)
  let g1 := addToHand gBase decodeTransmissions ⟨0⟩
  let dt1 := handCardNamed g1 ⟨0⟩ "Decode Transmissions"
  let g1Res := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast dt1.id)) ⟨0⟩ .pay) 40
  let draw2To3 := (g1Res.handObjects ⟨0⟩).size == 3
  -- 2) Hand size 2 (2 other cards besides Decode Transmissions) -> hand size is 2 when resolving -> draws 2 (NO bonus!)
  let g2 := addToHand (addToHand (addToHand gBase decodeTransmissions ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let dt2 := handCardNamed g2 ⟨0⟩ "Decode Transmissions"
  let g2Res := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast dt2.id)) ⟨0⟩ .pay) 40
  let hand2NoBonus := (g2Res.handObjects ⟨0⟩).size == 4
  -- 3) Quantum Riddler + Thought Reflection + Decode Transmissions with empty hand ->
  --    Quantum Riddler applies FIRST (2 -> 3), then Thought Reflection doubles each (3 -> 6),
  --    and Quantum Riddler does NOT re-apply! (Rulings 5225, 5234)
  let g3 := addToHand (addPermanent gBase thoughtReflectionDef ⟨0⟩ ⟨0⟩) decodeTransmissions ⟨0⟩
  let dt3 := handCardNamed g3 ⟨0⟩ "Decode Transmissions"
  let g3Res := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast dt3.id)) ⟨0⟩ .pay) 40
  let riddlerBeforeThoughtReflection := (g3Res.handObjects ⟨0⟩).size == 6
  draw2To3 && hand2NoBonus && riddlerBeforeThoughtReflection

/-! ### 8. Moonlit Meditation (Rulings 5190, 5206, 5211, 5260) -/

#guard
  -- 1) First token each turn (Monster Role enchantment token — non-artifact non-creature! Ruling 5260)
  --    replaced with copy of enchanted Grizzly Bears.
  let g0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 moonlitMeditation bears0 ⟨0⟩ ⟨0⟩
  let s1 := handCardNamed g1 ⟨0⟩ "Make Role"
  let g2 := passBoth (mustApply (proposeTargeted g1 ⟨0⟩ s1.id (.permanent bears0.id)) ⟨0⟩ .pay)
  let gAccept := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let replacedRoleWithBear := (gAccept.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 2 &&
    !onBattlefield gAccept "Monster"
  -- 2) Declining prevents applying it on a second token created later the same turn (Ruling 5206)!
  let gDecl := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
  let createdRole := onBattlefield gDecl "Monster" && (gDecl.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  let s2 := handCardNamed gDecl ⟨0⟩ "Make Role"
  let gDecl2 := Idle.settle (mustApply (proposeTargeted gDecl ⟨0⟩ s2.id (.permanent bears0.id)) ⟨0⟩ .pay) 40
  let noSecondPrompt := (gDecl2.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  -- 3) Creating a token BEFORE Moonlit Meditation enters prevents replacement that turn (Ruling 5211)!
  let gPre0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let preBears := namedPermanent gPre0 "Grizzly Bears"
  let preS1 := handCardNamed gPre0 ⟨0⟩ "Make Role"
  let gPre1 := Idle.settle (mustApply (proposeTargeted gPre0 ⟨0⟩ preS1.id (.permanent preBears.id)) ⟨0⟩ .pay) 40
  let gPre2 := addAttachedAura gPre1 moonlitMeditation (namedPermanent gPre1 "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let preS2 := handCardNamed gPre2 ⟨0⟩ "Make Role"
  let gPre3 := Idle.settle (mustApply (proposeTargeted gPre2 ⟨0⟩ preS2.id (.permanent preBears.id)) ⟨0⟩ .pay) 40
  let priorTokenBlocked := (gPre3.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  -- 4) Enchanting a legendary permanent -> copy is legendary -> Legend Rule triggers (Ruling 5190)!
  let gLeg0 := everyColor (addToHand (addPermanent eoeMain legendaryBear ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let legBear := namedPermanent gLeg0 "Legend Bear"
  let gLeg1 := addAttachedAura gLeg0 moonlitMeditation legBear ⟨0⟩ ⟨0⟩
  let legS := handCardNamed gLeg1 ⟨0⟩ "Make Role"
  let gLeg2 := passBoth (mustApply (proposeTargeted gLeg1 ⟨0⟩ legS.id (.permanent legBear.id)) ⟨0⟩ .pay)
  let gLeg3 := mustApply gLeg2 ⟨0⟩ .accept
  let legendRuleFired :=
    match gLeg3.pending with
    | .chooseLegend ⟨0⟩ _ _ => true
    | _ => false
  replacedRoleWithBear && createdRole && noSecondPrompt && priorTokenBlocked && legendRuleFired

/-! ### 9. Frenzied Baloth: unpreventable combat damage (Fog + Protection), preventable noncombat, uncounterable (Rulings 5098, 5125, 5233) -/

#guard
  -- 1) Frenzied Baloth (3/2 trample haste) vs Fog -> combat damage is NOT prevented!
  let g0 := everyColor (everyColor (addToHand (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) fogDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let g1 := skipToPending g0 .declareAttackers 40
  let bal := namedPermanent g1 "Frenzied Baloth"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bal.id])
  let g3 := mustApply g2 ⟨0⟩ .pass
  let fog := handCardNamed g3 ⟨1⟩ "Fog"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨1⟩ (.cast fog.id)) ⟨1⟩ .pay) 40
  let g5 := skipTo g4 .postcombatMain 60
  let beatFog := life g5 ⟨1⟩ == 17
  -- 2) Protection from green blocked by Pro-Green Knight (2/2): Frenzied Baloth deals lethal 2 to Knight (and 1 tramples over)! (Ruling 5233)
  let gP0 := addPermanent (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) proGreenKnight ⟨1⟩ ⟨1⟩
  let gP1 := skipToPending gP0 .declareAttackers 40
  let balP := namedPermanent gP1 "Frenzied Baloth"
  let gP2 := mustApply gP1 ⟨0⟩ (.declareAttackers #[balP.id])
  let gP3 := skipToPending gP2 .declareBlockers 40
  let knt := namedPermanent gP3 "Pro-Green Knight"
  let gP4 := mustApply gP3 ⟨1⟩ (.declareBlockers #[(knt.id, balP.id)])
  let gP5 := skipTo gP4 .postcombatMain 60
  let beatProtection := !onBattlefield gP5 "Pro-Green Knight" && life gP5 ⟨1⟩ == 19
  -- 3) Noncombat damage IS still prevented even with Frenzied Baloth on the battlefield!
  let gNC0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) preventAllDmgDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bolt := handCardNamed gNC0 ⟨0⟩ "Lightning Bolt"
  let gNC1 := mustApply (proposeTargeted gNC0 ⟨0⟩ bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gNC2 := mustApply gNC1 ⟨0⟩ .pass
  let sp := handCardNamed gNC2 ⟨1⟩ "Safe Passage Test"
  let gNC3 := Idle.settle (mustApply (mustApply gNC2 ⟨1⟩ (.cast sp.id)) ⟨1⟩ .pay) 40
  let noncombatStillPrevented := life gNC3 ⟨1⟩ == 20
  -- 4) Counterspell can target Frenzied Baloth / creature spell you control, but fails to counter it (Ruling 5098)!
  let gC0 := everyColor (everyColor (addToHand (addToHand eoeMain frenziedBaloth ⟨0⟩) counterspellDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let fbHand := handCardNamed gC0 ⟨0⟩ "Frenzied Baloth"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.cast fbHand.id)) ⟨0⟩ .pay
  let stId := gC1.stack[0]!.objectId
  let gC2 := mustApply gC1 ⟨0⟩ .pass
  let cs := handCardNamed gC2 ⟨1⟩ "Counterspell"
  let gC3 := Idle.settle (mustApply (proposeTargeted gC2 ⟨1⟩ cs.id (.card stId)) ⟨1⟩ .pay) 40
  let uncounterableResolved := onBattlefield gC3 "Frenzied Baloth"
  beatFog && beatProtection && noncombatStillPrevented && uncounterableResolved

/-! ### 10. Tapestry Warden: Spacecraft & Planet toughness stationing, LKI, removal, real power (Rulings 5161, 5203, 5248) -/

#guard
  -- 1) Stationing a Planet (Adagia) AND a Spacecraft (Dawnsire) with a 0/4 Wall adds 4 charge counters!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent eoeMain tapestryWarden ⟨0⟩ ⟨0⟩) zeroFourWall ⟨0⟩ ⟨0⟩) adagiaWindsweptBastion ⟨0⟩ ⟨0⟩) dawnsireSunstarDreadnought ⟨0⟩ ⟨0⟩
  let wall := namedPermanent g0 "Test Wall"
  let adagia := namedPermanent g0 "Adagia, Windswept Bastion"
  let dawnsire := namedPermanent g0 "Dawnsire, Sunstar Dreadnought"
  let runStation (g : Game) (srcId : ObjectId) (idx : Nat) (tapId : ObjectId) : Game :=
    let g1 := mustApply g ⟨0⟩ (.activate srcId idx)
    let g2 := if g1.pending == .activateManaAbilities ⟨0⟩ then mustApply g1 ⟨0⟩ .pay else g1
    mustApply g2 ⟨0⟩ (.choosePermanents #[tapId])
  -- Station Planet (Adagia ability 1 is Station; ability 0 is {T}: Add {W})
  let adagiaStationIdx := (adagia.printed.allActivatedAbilities.findIdx? (·.tag? == some .station)).getD 1
  let gPl2 := Idle.settle (runStation g0 adagia.id adagiaStationIdx wall.id) 40
  let planetGot4 := (namedPermanent gPl2 "Adagia, Windswept Bastion").status.counterCount .charge == 4
  -- Station Spacecraft (Dawnsire ability 0 is Station)
  let dawnStationIdx := (dawnsire.printed.allActivatedAbilities.findIdx? (·.tag? == some .station)).getD 0
  let gSp2 := Idle.settle (runStation g0 dawnsire.id dawnStationIdx wall.id) 40
  let spacecraftGot4 := (namedPermanent gSp2 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 4
  -- 2) LKI toughness when tapped creature leaves before station resolves (Ruling 5161)!
  let gLki1 := runStation g0 dawnsire.id dawnStationIdx wall.id
  let gLki2 := gLki1.destroyPermanent (namedPermanent gLki1 "Test Wall")
  let gLki3 := Idle.settle gLki2 40
  let lkiUsedToughness := (namedPermanent gLki3 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 4
  -- 3) If Tapestry Warden leaves before station resolves, uses power (0) instead of toughness (4) (Ruling 5203)!
  let gRm1 := runStation g0 dawnsire.id dawnStationIdx wall.id
  let gRm2 := gRm1.destroyPermanent (namedPermanent gRm1 "Tapestry Warden")
  let gRm3 := Idle.settle gRm2 40
  let removedUsedPower := (namedPermanent gRm3 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 0
  -- 4) Tapestry Warden does NOT change actual power (Cut Propulsion deals 0 damage to 0/4 Wall — Ruling 5248)!
  let gCp0 := everyColor (addToHand g0 cutPropulsion ⟨0⟩) ⟨0⟩ 4
  let cp := handCardNamed gCp0 ⟨0⟩ "Cut Propulsion"
  let gCp1 := Idle.settle (mustApply (proposeTargeted gCp0 ⟨0⟩ cp.id (.permanent wall.id)) ⟨0⟩ .pay) 40
  let powerUnchanged := gCp1.power (namedPermanent gCp1 "Test Wall") == 0 &&
    (namedPermanent gCp1 "Test Wall").status.damage == 0
  planetGot4 && spacecraftGot4 && lkiUsedToughness && removedUsedPower && powerUnchanged

/-! ### 11. The Dominion Bracelet (Rulings 5201, 5255, 5280) -/

private def braceletFixture (mana : Nat) : Game :=
  let g0 := withRedMana (addPermanent (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) theDominionBracelet ⟨0⟩ ⟨0⟩) ⟨0⟩ mana
  g0.attachSourceTo (namedPermanent g0 "The Dominion Bracelet") (namedPermanent g0 "Grizzly Bears")

-- With only 11 mana -> cannot pay {12} (15 - 3 power including +1/+1)
#guard
  let g11a := braceletFixture 11
  let res := (g11a.apply ⟨0⟩ (.activate (namedPermanent g11a "Grizzly Bears").id 0)).bind fun s =>
    (s.apply ⟨0⟩ (.target (.player ⟨1⟩))).bind fun s2 => s2.apply ⟨0⟩ .pay
  match res with
  | .error _ => true
  | .ok gAfter => onBattlefield gAfter "The Dominion Bracelet" && gAfter.stack.isEmpty

-- With 12 mana -> succeeds, exiles The Dominion Bracelet, keeps Grizzly Bears!
#guard
  let g1 := braceletFixture 12
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears1.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  inExile g3 "The Dominion Bracelet" && onBattlefield g3 "Grizzly Bears"

-- Advance to player 1's turn -> player 0 controls player 1!
#guard
  let g1 := braceletFixture 12
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears1.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := advanceToPlayerMain g3 ⟨1⟩
  g4.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩

/-! ### 12. Close Encounter: battlefield creature (live + LKI), warped card in exile, 0 candidates (Ruling 5208) -/

#guard
  -- 1) 0 creatures and 0 warped cards -> uncastable!
  let gEmpty := everyColor (addToHand (addPermanent eoeMain hillGiant ⟨1⟩ ⟨1⟩) closeEncounter ⟨0⟩) ⟨0⟩ 4
  let ce0 := handCardNamed gEmpty ⟨0⟩ "Close Encounter"
  let uncastableEmpty := isErr (gEmpty.apply ⟨0⟩ (.cast ce0.id))
  -- 2) Choose battlefield creature (Craw Wurm 6/4), destroy it before resolution -> LKI power 6 kills Hill Giant (3/3)! (Ruling 5208)
  let gBf0 := addPermanent gEmpty crawWurm ⟨0⟩ ⟨0⟩
  let ce1 := handCardNamed gBf0 ⟨0⟩ "Close Encounter"
  let giant1 := namedPermanent gBf0 "Hill Giant"
  let gBf1 := mustApply (proposeTargeted gBf0 ⟨0⟩ ce1.id (.permanent giant1.id)) ⟨0⟩ .pay
  let gBf2 := gBf1.destroyPermanent (namedPermanent gBf1 "Craw Wurm")
  let gBf3 := Idle.settle gBf2 40
  let lkiKilledGiant := !onBattlefield gBf3 "Hill Giant" && inGraveyard gBf3 ⟨1⟩ "Hill Giant"
  -- 3) Choose warped creature card in exile (Bygone Colossus 9/9) -> deals 9 damage and kills Hill Giant!
  let gW0 := everyColor (addToHand (addToHand (addPermanent eoeMain hillGiant ⟨1⟩ ⟨1⟩) bygoneColossus ⟨0⟩) closeEncounter ⟨0⟩) ⟨0⟩ 8
  let col := handCardNamed gW0 ⟨0⟩ "Bygone Colossus"
  let gW1 := Idle.settle (mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast col.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let gW2 := Idle.settle (skipTo gW1 .end 40) 40
  let gW3 := everyColor (advanceToPlayerMain gW2 ⟨0⟩) ⟨0⟩ 4
  let ceW := handCardNamed gW3 ⟨0⟩ "Close Encounter"
  let giantW := namedPermanent gW3 "Hill Giant"
  let gW4 := Idle.settle (mustApply (proposeTargeted gW3 ⟨0⟩ ceW.id (.permanent giantW.id)) ⟨0⟩ .pay) 40
  let warpedExileKilledGiant := !onBattlefield gW4 "Hill Giant" && inGraveyard gW4 ⟨1⟩ "Hill Giant"
  uncastableEmpty && lkiKilledGiant && warpedExileKilledGiant

/-! ### 13. Lightstall Inquisitor, Kav Landseeker (+ Exalted Sunborn), Singularity Rupture, Secluded Starforge -/

#guard
  -- 1) Lightstall Inquisitor: opponent exiles Forest -> plays it from exile entering TAPPED!
  let gLi0 := everyColor (addToHand (addToHand eoeMain lightstallInquisitor ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 4
  let li := handCardNamed gLi0 ⟨0⟩ "Lightstall Inquisitor"
  let gLi1 := Idle.settle (mustApply (mustApply gLi0 ⟨0⟩ (.cast li.id)) ⟨0⟩ .pay) 40
  let exiledForest := inExile gLi1 "Forest"
  let gLi2 := advanceToPlayerMain gLi1 ⟨1⟩
  let fEx := (gLi2.objects.find? (fun o => o.name == "Forest" && o.zone == .exile)).get!
  let gLi3 := mustApply gLi2 ⟨1⟩ (.playLand fEx.id)
  let lightstallLandTapped := onBattlefield gLi3 "Forest" && (namedPermanent gLi3 "Forest").status.tapped
  -- 2) Kav Landseeker + Exalted Sunborn: creates 2 Lander tokens; NOT sacrificed on current end step;
  --    BOTH sacrificed on player 0's NEXT turn's end step! (Rulings 5159, 5222)
  let gKl0 := everyColor (addPermanent (addToHand eoeMain kavLandseeker ⟨0⟩) exaltedSunborn ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let kl := handCardNamed gKl0 ⟨0⟩ "Kav Landseeker"
  let gKl1 := Idle.settle (mustApply (mustApply gKl0 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay) 40
  let created2Landers := (gKl1.battlefield.filter (fun o => o.name == "Lander")).size == 2
  let gKlEnd0 := Idle.settle (skipTo gKl1 .end 40) 40
  let stillThereEnd0 := (gKlEnd0.battlefield.filter (fun o => o.name == "Lander")).size == 2
  let gKlNextMain := advanceToPlayerMain gKlEnd0 ⟨0⟩
  let gKlEnd1 := Idle.settle (skipTo gKlNextMain .end 40) 40
  let bothSacrificedNextTurn := (gKlEnd1.battlefield.filter (fun o => o.name == "Lander")).size == 0
  -- 3) Singularity Rupture: 0 targets destroys creatures without milling (Ruling 5289);
  --    2 targets with different library sizes each mill their own half!
  let gSr0 := everyColor (addPermanent (addToHand eoeMain singularityRupture ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let sr0 := handCardNamed gSr0 ⟨0⟩ "Singularity Rupture"
  let lib0Before := (libraryObjs gSr0 ⟨0⟩).size
  let lib1Before := (libraryObjs gSr0 ⟨1⟩).size
  let gSrZero := Idle.settle (mustApply (mustApply (mustApply gSr0 ⟨0⟩ (.cast sr0.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let zeroTargetsOk := !onBattlefield gSrZero "Grizzly Bears" &&
    (libraryObjs gSrZero ⟨0⟩).size == lib0Before && (libraryObjs gSrZero ⟨1⟩).size == lib1Before
  -- Give player 0 2 extra library cards so lib0 != lib1
  let gSrAsym := addToLibraryTop (addToLibraryTop gSr0 forest ⟨0⟩) forest ⟨0⟩
  let l0A := (libraryObjs gSrAsym ⟨0⟩).size
  let l1A := (libraryObjs gSrAsym ⟨1⟩).size
  let srA := handCardNamed gSrAsym ⟨0⟩ "Singularity Rupture"
  let gSrA1 := mustApply (mustApply (mustApply gSrAsym ⟨0⟩ (.cast srA.id)) ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])) ⟨0⟩ .pay
  let gSrA2 := Idle.settle gSrA1 40
  let asymMillOk := (libraryObjs gSrA2 ⟨0⟩).size == l0A - (l0A / 2) &&
    (libraryObjs gSrA2 ⟨1⟩).size == l1A - (l1A / 2) && (l0A / 2 != l1A / 2)
  -- 4) Secluded Starforge: {X}, {T}, Tap X untapped artifacts -> X = 2 gives +2/+0!
  let gSf0 := everyColor (addPermanent (addPermanent (addPermanent (addPermanent eoeMain secludedStarforge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sf := namedPermanent gSf0 "Secluded Starforge"
  let bearsSf := namedPermanent gSf0 "Grizzly Bears"
  let ccSf := namedPermanent gSf0 "Chrome Companion"
  let nbSf := namedPermanent gSf0 "Nutrient Block"
  let gSf1 := mustApply (mustApply (mustApply (mustApply gSf0 ⟨0⟩ (.activate sf.id 1)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bearsSf.id))) ⟨0⟩ .pay
  let gSf2 := Idle.settle (mustApply gSf1 ⟨0⟩ (.choosePermanents #[ccSf.id, nbSf.id])) 40
  let starforgeOk := gSf2.power (namedPermanent gSf2 "Grizzly Bears") == 4 &&
    (namedPermanent gSf2 "Chrome Companion").status.tapped && (namedPermanent gSf2 "Nutrient Block").status.tapped
  exiledForest && lightstallLandTapped && created2Landers && stillThereEnd0 &&
    bothSacrificedNextTurn && zeroTargetsOk && asymMillOk && starforgeOk

/-! ### 14a. Possibility Technician (Ruling 5140) -/

#guard
  let gPt0 := everyColor (addToLibraryTop (addToHand eoeMain possibilityTechnician ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 8
  let pt := handCardNamed gPt0 ⟨0⟩ "Possibility Technician"
  let gPt1 := Idle.settle (mustApply (mustApply (mustApply gPt0 ⟨0⟩ (.cast pt.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay) 40
  let boltEx := (gPt1.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile)).get!
  let playableWithTech := gPt1.mayPlay ⟨0⟩ boltEx
  let gPt2 := gPt1.destroyPermanent (namedPermanent gPt1 "Possibility Technician")
  let notPlayableNoKavu := !gPt2.mayPlay ⟨0⟩ boltEx
  let gPt3 := addPermanent (advanceToPlayerMain gPt2 ⟨0⟩) kavuAlly ⟨0⟩ ⟨0⟩
  let boltEx3 := (gPt3.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile)).get!
  let playableAfterTechLeft := gPt3.mayPlay ⟨0⟩ boltEx3
  playableWithTech && notPlayableNoKavu && playableAfterTechLeft

/-! ### 14b. Weftwalking (any-player active-turn first spell free) -/

#guard
  let gWf0 := addToHand (addPermanent eoeMain weftwalking ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩
  let gWf1 := advanceToPlayerMain gWf0 ⟨1⟩
  let cw1 := handCardNamed gWf1 ⟨1⟩ "Craw Wurm"
  let gWf1a := mustApply gWf1 ⟨1⟩ (.cast cw1.id)
  let gWf1b := if (match gWf1a.pending with | .chooseAlternativeCast .. => true | _ => false) then mustApply gWf1a ⟨1⟩ (.announceAlternativeCast true) else gWf1a
  let gWf2 := Idle.settle (if gWf1b.pending == .activateManaAbilities ⟨1⟩ then mustApply gWf1b ⟨1⟩ .pay else gWf1b) 40
  onBattlefield gWf2 "Craw Wurm"

/-! ### 14c. Sothera, the Supervoid -/

#guard
  let gSo0 := addPermanent (addPermanent (addPermanent eoeMain sotheraTheSupervoid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let gSo1 := Idle.settle (gSo0.destroyPermanent (namedPermanent gSo0 "Grizzly Bears")) 40
  let oppExiledWurm := inExile gSo1 "Craw Wurm"
  let gSo2 := Idle.settle (skipTo gSo1 .end 40) 40
  oppExiledWurm && !onBattlefield gSo2 "Sothera, the Supervoid" &&
    onBattlefield gSo2 "Craw Wurm" &&
    (namedPermanent gSo2 "Craw Wurm").controller == some ⟨0⟩ &&
    counters gSo2 "Craw Wurm" == 2

/-! ### 14d. Xu-Ifit, Osteoharmonist (Rulings 5156, 5157) -/

#guard
  let gXu0 := addToGraveyard (addPermanent (addPermanent eoeMain xuIfitOsteoharmonist ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) famishedWorldsire ⟨0⟩
  let xu := namedPermanent gXu0 "Xu-Ifit, Osteoharmonist"
  let fwGy := namedGraveyardCard gXu0 ⟨0⟩ "Famished Worldsire"
  let gXuA := mustApply (mustApply gXu0 ⟨0⟩ (.activate xu.id 0)) ⟨0⟩ (.target (.card fwGy.id))
  let gXuFw := Idle.settle (if gXuA.pending == .activateManaAbilities ⟨0⟩ then mustApply gXuA ⟨0⟩ .pay else gXuA) 40
  let xuStrippedDevour := inGraveyard gXuFw ⟨0⟩ "Famished Worldsire" && onBattlefield gXuFw "Forest"
  let gXuD0 := addToGraveyard (addPermanent eoeMain xuIfitOsteoharmonist ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩
  let xuD := namedPermanent gXuD0 "Xu-Ifit, Osteoharmonist"
  let ddGy := namedGraveyardCard gXuD0 ⟨0⟩ "Dockworker Drone"
  let gXuDA := mustApply (mustApply gXuD0 ⟨0⟩ (.activate xuD.id 0)) ⟨0⟩ (.target (.card ddGy.id))
  let gXuD1 := Idle.settle (if gXuDA.pending == .activateManaAbilities ⟨0⟩ then mustApply gXuDA ⟨0⟩ .pay else gXuDA) 40
  let ddXu := namedPermanent gXuD1 "Dockworker Drone"
  let xuNoDevourIsSkeleton := xuStrippedDevour && gXuD1.hasSubtype ddXu .skeleton &&
    (gXuD1.effectiveKeywords ddXu).isEmpty && counters gXuD1 "Dockworker Drone" == 0
  let gXu2 := gXuD1.createEffect (.keywordsUntilEot ddXu.id #[Keyword.haste])
  let xuKeepsLaterAbility := gXu2.hasSimpleKeyword (namedPermanent gXu2 "Dockworker Drone") .haste
  xuNoDevourIsSkeleton && xuKeepsLaterAbility

/-! ### 14e. Cryoshatter (Ruling 5279) -/

#guard
  let gCrW0 := everyColor (addToHand (addPermanent eoeMain crawWurm ⟨1⟩ ⟨1⟩) shock ⟨0⟩) ⟨0⟩ 4
  let gCrW1 := addAttachedAura gCrW0 cryoshatter (namedPermanent gCrW0 "Craw Wurm") ⟨0⟩ ⟨0⟩
  let cwCr := namedPermanent gCrW1 "Craw Wurm"
  let shW := handCardNamed gCrW1 ⟨0⟩ "Shock"
  let gCrW2 := passBoth (mustApply (proposeTargeted gCrW1 ⟨0⟩ shW.id (.permanent cwCr.id)) ⟨0⟩ .pay)
  let gCrW3 := gCrW2.destroyPermanent (namedPermanent gCrW2 "Cryoshatter")
  let gCrW4 := Idle.settle gCrW3 40
  !onBattlefield gCrW4 "Craw Wurm" && inGraveyard gCrW4 ⟨1⟩ "Craw Wurm"

/-! ### 14f. Astelli Reclaimer (Ruling 5105) -/

#guard
  let gAr0 := everyColor (addToGraveyard (addToHand eoeMain astelliReclaimer ⟨0⟩) allFatesScroll ⟨0⟩) ⟨0⟩ 6
  let ar := handCardNamed gAr0 ⟨0⟩ "Astelli Reclaimer"
  let afsGy := namedGraveyardCard gAr0 ⟨0⟩ "All-Fates Scroll"
  let gAr1 := passBoth (mustApply (mustApply (mustApply gAr0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let gAr2 := Idle.settle (mustApply gAr1 ⟨0⟩ (.target (.card afsGy.id))) 40
  onBattlefield gAr2 "All-Fates Scroll"

/-! ### 14g. Synthesizer Labship Layer-7b timestamp (Ruling 5148) -/

#guard
  let gLab0 := addPermanent (addPermanent eoeMain synthesizerLabship ⟨0⟩ ⟨0⟩) atmosphericGreenhouse ⟨0⟩ ⟨0⟩
  let ag0 := namedPermanent gLab0 "Atmospheric Greenhouse"
  let lab0 := namedPermanent gLab0 "Synthesizer Labship"
  let gLab1 := (gLab0.addCounters ag0 .charge 8).addCounters lab0 .charge 2
  let agStationed := gLab1.power (namedPermanent gLab1 "Atmospheric Greenhouse") == 5 &&
    gLab1.toughness (namedPermanent gLab1 "Atmospheric Greenhouse") == 4
  let gLab2 := skipToPending gLab1 (.chooseTargets ⟨0⟩) 40
  let gLab3 := Idle.settle (mustApply gLab2 ⟨0⟩ (.target (.permanent ag0.id))) 40
  let labshipOverwrotePT := gLab3.power (namedPermanent gLab3 "Atmospheric Greenhouse") == 2 &&
    gLab3.toughness (namedPermanent gLab3 "Atmospheric Greenhouse") == 2
  -- Even adding more charge counters later does not change the Station P/T timestamp (Ruling 5148):
  let gLab4 := gLab3.addCounters (namedPermanent gLab3 "Atmospheric Greenhouse") .charge 2
  let stillTwoTwo := gLab4.power (namedPermanent gLab4 "Atmospheric Greenhouse") == 2 &&
    gLab4.toughness (namedPermanent gLab4 "Atmospheric Greenhouse") == 2
  agStationed && labshipOverwrotePT && stillTwoTwo

end Mtg.Engine.Tests.EdgeOfEternities
end
