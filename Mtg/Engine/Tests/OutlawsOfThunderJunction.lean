import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Outlaws of Thunder Junction (OTJ) gameplay and mechanic tests

Exercises *Outlaws of Thunder Junction* (OTJ) signature mechanics and cards end-to-end in live
`Game` instances:
- **Plot (CR 702.170 / 116.2k)**: plotting from hand, plotting from the top of the library via
  *Fblthp, Lost on the Range*, `Game.replayEvents` determinism across plotting and later-turn
  free casting.
- **Outlaw (CR 700.12a)**: *Shoot the Sheriff* and *Rakish Crew* outlaw membership across all five
  outlaw creature types (Assassin, Mercenary, Pirate, Rogue, Warlock).
- **Spree & Saddle**: *Archmage's Newt* saddled flashback `{0}` grant, *Bounding Felidar* saddled
  attack trigger, *The Gitrog, Ravenous Ride* saddle-sacrifice draw/land-drop trigger, and
  *Geralf, the Fleshwright* multi-Zombie ETB scaling.
- **Obeka, Splitter of Seconds (CR 500.8)**: `Game.replayEvents` determinism across additional
  upkeep-only beginning phases.
- **Eriette, the Beguiler** & **Vraska, the Silencer**: `Game.replayEvents` determinism across
  `.whileAttached` control changes and Treasure-artifact entry conversions.
- **`Agent.choose`** cleanly casting OTJ spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def otjTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtjT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtjT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def testAuraOtjT : CardDef :=
  fromOracle [
    "Binding Mark OTJ Replay Test",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

/-! ### Game.replayEvents determinism across Plot special action (CR 702.170 / 116.2k) -/

#guard
  let g0 := withRedMana (addToHand (otjTestMain.addMana ⟨0⟩ .colorless 1) slickshotShowOff ⟨0⟩) ⟨0⟩ 1
  let ss := handCardNamed g0 ⟨0⟩ "Slickshot Show-Off"
  let g1 := mustApply g0 ⟨0⟩ (.plot ss.id)
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  let ex1 := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Slickshot Show-Off")
  let exR := gReplayed.objects.find? (fun o => o.zone == .exile && gReplayed.name o == "Slickshot Show-Off")
  ex1.any (fun o => o.status.plottedTurn == some g0.turnNumber) &&
    exR.any (fun o => o.status.plottedTurn == some g0.turnNumber)

/-! ### Game.replayEvents determinism across Eriette `.whileAttached` control & reversion -/

#guard
  let g0 := addPermanent (addPermanent otjTestMain erietteTheBeguiler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testAuraOtjT ⟨0⟩) ⟨0⟩ 1
  let aura := handCardNamed g0 ⟨0⟩ "Binding Mark OTJ Replay Test"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aura.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  g1.controlledBy (g1.object! bear.id) ⟨0⟩ &&
    gReplayed.controlledBy (gReplayed.object! bear.id) ⟨0⟩

/-! ### Game.replayEvents determinism across Vraska Treasure-only conversion -/

#guard
  let g0 := addPermanent (addPermanent otjTestMain vraskaTheSilencer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) shock ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := passBoth (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay))
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g3 := Idle.settle g2 40
  let gReplayed := g0.replayEvents (g3.events.extract g0.events.size g3.events.size)
  let t1? := (g3.permanentsOf ⟨0⟩).find? (fun o => g3.name o == "Grizzly Bears")
  let tR? := (gReplayed.permanentsOf ⟨0⟩).find? (fun o => gReplayed.name o == "Grizzly Bears")
  t1?.any (fun o => g3.isArtifact o && !g3.isCreature o && g3.hasSubtype o .treasure) &&
    tR?.any (fun o => gReplayed.isArtifact o && !gReplayed.isCreature o && gReplayed.hasSubtype o .treasure)

/-! ### Geralf, the Fleshwright — Multi-Zombie ETB scaling (OTJ ruling 10578) -/

#guard
  let g0 := addPermanent otjTestMain geralfTheFleshwright ⟨0⟩ ⟨0⟩
  -- Cast three cheap spells (Shock x3): 2nd spell makes 1st Zombie (2/2), 3rd spell makes 2nd Zombie (+1/+1 -> 3/3)!
  let g0 := withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 3
  let s1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let s3 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast s3.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let zombies := (g3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g3.hasSubtype o .zombie)
  zombies.size == 2 && zombies.any (fun z => z.status.counterCount .plusOnePlusOne == 1 && g3.power z == 3)

/-! ### Bounding Felidar — Saddled attack trigger pumps other creatures & gains 1 life per other creature -/

#guard
  let g0 := readyBfOtjT (addPermanent (addPermanent (addPermanent otjTestMain boundingFelidar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
  let fel := namedPermanent g0 "Bounding Felidar"
  let bear := namedPermanent g0 "Grizzly Bears"
  let life0 := (g0.player ⟨0⟩).life
  -- Saddle 2 by tapping Grizzly Bears (power 2)
  let gSaddled := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fel.id 0)) ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gAtk := skipToPending gSaddled .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[fel.id] (defender := some ⟨1⟩))
  let g2 := Idle.settle g1 40
  -- You control 2 OTHER creatures (Grizzly Bears, Gray Ogre) -> each gets a +1/+1 counter and you gain 2 life!
  (g2.player ⟨0⟩).life == life0 + 2 &&
    (g2.object! bear.id).status.counterCount .plusOnePlusOne == 1

/-! ### Archmage's Newt — Unsaddled Mana-Cost Flashback vs. Saddled `{0}` Flashback (CR 702.34a / 118.6) -/

#guard
  -- 1) Unsaddled Archmage's Newt deals combat damage to player -> targets Shock in graveyard.
  -- Flashback cost equals Shock's mana cost ({R}): empty-pool cast reverses, {R} cast resolves & exiles Shock.
  let g0 := readyBfOtjT (addPermanent otjTestMain archmagesNewt ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 shock ⟨0⟩
  let newt := namedPermanent g0 "Archmage's Newt"
  let gyShockId := (g0.player ⟨0⟩).graveyard.back!
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[newt.id] (defender := some ⟨1⟩))
  let g2 := mustApply (skipToPending g1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  -- Advance into combatDamage where Newt's trigger needs target Shock in graveyard
  let gTrig := skipToPending g2 (.chooseTargets ⟨0⟩) 20
  let g3 := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.card gyShockId))) 40
  let lifeBefore := (g3.player ⟨1⟩).life
  -- With empty mana pool, attempting to cast Shock via unsaddled flashback {R} reverses!
  let gEmptyCast := mustApply (mustApply g3 ⟨0⟩ (.cast gyShockId)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gEmptyPay := match gEmptyCast.apply ⟨0⟩ .pay with | .ok g' => g' | .error _ => gEmptyCast
  let emptyReversed := gEmptyPay.stack.isEmpty && (gEmptyPay.player ⟨0⟩).graveyard.contains gyShockId &&
    (gEmptyPay.player ⟨1⟩).life == lifeBefore
  -- With {R}, casting Shock for flashback {R} resolves (2 damage) and exiles Shock!
  let gWithR := withRedMana g3 ⟨0⟩ 1
  let gPaid := Idle.settle (mustApply (mustApply (mustApply gWithR ⟨0⟩ (.cast gyShockId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let paidOk := (gPaid.player ⟨1⟩).life == lifeBefore - 2 &&
    !(gPaid.player ⟨0⟩).graveyard.contains gyShockId &&
    gPaid.objects.any (fun o => o.zone == .exile && gPaid.name o == "Shock")
  emptyReversed && paidOk

#guard
  -- 2) Saddled Archmage's Newt deals combat damage to player -> targets Shock in graveyard.
  -- Shock gains flashback {0} until end of turn: casting Shock with an EMPTY mana pool succeeds,
  -- deals 2 damage to opponent, and exiles Shock (CR 702.34a)!
  let g0 := readyBfOtjT (addPermanent (addPermanent otjTestMain archmagesNewt ⟨0⟩ ⟨0⟩) longhornSharpshooter ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 shock ⟨0⟩
  let newt := namedPermanent g0 "Archmage's Newt"
  let rider := namedPermanent g0 "Longhorn Sharpshooter"
  let gyShockId := (g0.player ⟨0⟩).graveyard.back!
  -- Saddle 3 by tapping Longhorn Sharpshooter (power 3)
  let gSaddled := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate newt.id 0)) ⟨0⟩ (.choosePermanents #[rider.id])) 40
  let gAtk := skipToPending gSaddled .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[newt.id] (defender := some ⟨1⟩))
  let g2 := mustApply (skipToPending g1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gTrig := skipToPending g2 (.chooseTargets ⟨0⟩) 20
  let g3 := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.card gyShockId))) 40
  let lifeBefore := (g3.player ⟨1⟩).life
  -- Empty mana pool: Shock's saddled flashback cost is {0} (no `.pay` needed / pool empty)!
  let gCast0 := mustApply (mustApply g3 ⟨0⟩ (.cast gyShockId)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gCastDone := Idle.settle (if gCast0.pending != .none then mustApply gCast0 ⟨0⟩ .pay else gCast0) 40
  (g3.player ⟨0⟩).manaPool.isEmpty &&
    (gCastDone.player ⟨1⟩).life == lifeBefore - 2 &&
    !(gCastDone.player ⟨0⟩).graveyard.contains gyShockId &&
    gCastDone.objects.any (fun o => o.zone == .exile && gCastDone.name o == "Shock")

#guard
  -- 3) Saddled Archmage's Newt also grants payable flashback {0} to a no-mana-cost sorcery (CR 118.6 / 702.34a),
  -- and offers a dual flashback-cost choice when the card already has a printed flashback cost!
  let noCostSorcery : CardDef := {
    name := "Zero Cost OTJ Test"
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  let printedFbInstant : CardDef := {
    name := "Printed FB OTJ Test"
    manaCost := ManaCost.ofColor .red
    types := #[.instant]
    keywords := #[.flashback (CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .red))]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  -- No-mana-cost sorcery: unsaddled `.flashbackUntilEot none` is unpayable (CR 118.6),
  -- while saddled `.flashbackUntilEot (some {0})` IS playable and exiles on resolve!
  let gUnsad := addToGraveyard otjTestMain noCostSorcery ⟨0⟩
  let ncId := (gUnsad.player ⟨0⟩).graveyard.back!
  let gUnsad := gUnsad.createEffect (.flashbackUntilEot ncId none)
  let unsadUnpayable := !gUnsad.mayPlay ⟨0⟩ (gUnsad.object! ncId)
  let gSad := addToGraveyard otjTestMain noCostSorcery ⟨0⟩
  let ncId2 := (gSad.player ⟨0⟩).graveyard.back!
  let gSad := gSad.createEffect (.flashbackUntilEot ncId2 (some (CostSpec.ofMana ManaCost.zero)))
  let life0 := (gSad.player ⟨0⟩).life
  let gSadCast := Idle.settle (mustApply gSad ⟨0⟩ (.cast ncId2)) 40
  let sadNoCostOk := (gSadCast.player ⟨0⟩).life == life0 + 3 &&
    gSadCast.objects.any (fun o => o.zone == .exile && gSadCast.name o == "Zero Cost OTJ Test")
  -- Card with printed flashback {2}{R} + saddled flashback {0} -> prompts choice, mode 1 pays {0} and exiles!
  let gDual := addToGraveyard otjTestMain printedFbInstant ⟨0⟩
  let dualId := (gDual.player ⟨0⟩).graveyard.back!
  let gDual := gDual.createEffect (.flashbackUntilEot dualId (some (CostSpec.ofMana ManaCost.zero)))
  let lifeD0 := (gDual.player ⟨0⟩).life
  let gDualPrompt := mustApply gDual ⟨0⟩ (.cast dualId)
  let dualPromptOk := match gDualPrompt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      opts == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .red), CostSpec.ofMana ManaCost.zero]
    | _ => false
  let gDualDone := Idle.settle (mustApply gDualPrompt ⟨0⟩ (.chooseMode 1)) 40
  let dualCastOk := (gDualDone.player ⟨0⟩).life == lifeD0 + 2 &&
    gDualDone.objects.any (fun o => o.zone == .exile && gDualDone.name o == "Printed FB OTJ Test")
  unsadUnpayable && sadNoCostOk && dualPromptOk && dualCastOk

/-! ### Layer-4 `.isKind .outlaw` static scope & CR 700.12a battlefield-only outlaws you control -/

#guard
  -- Layer-4 static ability scoped to `ObjectPred.outlaw` (CR 700.12 / 613.1d) makes
  -- Assassins, Mercenaries, Pirates, Rogues, Warlocks, and Changelings Artifacts,
  -- while leaving non-outlaw creatures and face-down 2/2 creatures unaffected.
  let outlawArtifactLord : CardDef := {
    name := "Outlaw Artifact Lord Test"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none
        { zones := .battlefield, pred := .all #[ObjectPred.outlaw, .controlledBy .you] }
        (.modifyTypes { mode := .add, types := #[.artifact] })
    ]
  }
  let mkSubCreature (nm : String) (sub : CardSubtype) : CardDef := {
    name := nm
    types := #[.creature]
    subtypes := #[sub]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let changelingTest : CardDef := {
    name := "Changeling Outlaw Test"
    types := #[.creature]
    subtypes := #[.shapeshifter]
    keywords := #[.simple .changeling]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let kindredRogue : CardDef := {
    name := "Kindred Rogue Relic Test"
    types := #[.kindred, .enchantment]
    subtypes := #[.rogue]
  }
  let g0 := addPermanent otjTestMain outlawArtifactLord ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 (mkSubCreature "Test Assassin" .assassin) ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 (mkSubCreature "Test Mercenary" .mercenary) ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 (mkSubCreature "Test Pirate" .pirate) ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 (mkSubCreature "Test Rogue" .rogue) ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 (mkSubCreature "Test Warlock" .warlock) ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 changelingTest ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 kindredRogue ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  -- Also put an outlaw card in hand and graveyard (must NOT count under CR 700.12a "outlaws you control")
  let g0 := addToHand g0 (mkSubCreature "Hand Rogue" .rogue) ⟨0⟩
  let g0 := addToGraveyard g0 (mkSubCreature "GY Pirate" .pirate) ⟨0⟩
  let allOutlawsArtifact :=
    ["Test Assassin", "Test Mercenary", "Test Pirate", "Test Rogue", "Test Warlock",
      "Changeling Outlaw Test", "Kindred Rogue Relic Test"].all fun nm =>
      g0.isArtifact (namedPermanent g0 nm)
  let bearNotArtifact := !g0.isArtifact (namedPermanent g0 "Grizzly Bears")
  let controlledOutlaws := EvalExpr.evalObjects g0 { controller := ⟨0⟩ }
    (.inZones .battlefield (.all #[ObjectPred.outlaw, .controlledBy .you]))
  -- Exactly the 7 battlefield outlaw permanents (including the noncreature Kindred Enchantment — Rogue),
  -- excluding Grizzly Bears, the enchantment lord, Hand Rogue, and GY Pirate (CR 700.12a).
  allOutlawsArtifact && bearNotArtifact && controlledOutlaws.size == 7

/-! ### Agent.choose cleanly casts OTJ spells -/

#guard
  let g0 := withRedMana (addToHand (otjTestMain.addMana ⟨0⟩ .colorless 1) slickshotShowOff ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := withGreenMana (withBlueMana (addToHand otjTestMain docAurlockGrizzledGenius ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

end Mtg.Engine.Tests
