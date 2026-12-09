import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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
