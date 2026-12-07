import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 32 Regressions (Defect #39): APNAP pause-safe `.flipCoin`/`.rollDie`,
departed-chooser `[.payAnyLife]`, `InspectAction.sequentialPicks` chooser/rest preservation,
CR 616.1 pause-safe multi-spell `.counterStack`, departure-safe `RandomRequest.chooseIndex`
leave redirects, and non-stranding aborted-proposal / `.chooseAdditionalSacrifice` /
`.assistPlayer` leave-redirect & `isProposalPromptFor` cleanup -/
section Phase32Regressions

namespace Part32G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P32 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P32 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P32 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def landA : CardDef := { name := "P32 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P32 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part32 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part32 supplyIndex {i} failed: {e}"

private def curseAuraDef (name : String) : CardDef := {
  name
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[.enchantRestriction { domain := .player .any }]
}

private def twoPlayerTargets : TargetSpec := {
  slots := #[{ domain := .player .any }, { domain := .player .any }]
}

#guard
  -- 1. `.flipCoin` and `.rollDie`:
  --    (a) Empty `whoExpr` returns `{ succeeded := false }` without defaulting to `ctx.controller`
  --        or opening `Pending.resolveRandom (.chooseIndex _)`.
  --    (b) 3-player APNAP order on non-seat-0 active player (`p1 -> p2 -> p0`) for both
  --        `.flipCoin` and `.rollDie`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch
  let emptyFlipEff : Effect := {
    body := .bind ⟨0⟩ (.player (.flipCoin noPlayer))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let emptyRollEff : Effect := {
    body := .bind ⟨0⟩ (.player (.rollDie noPlayer 6))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let gEmptyFlip := g0.applyEffect p0 emptyFlipEff #[]
  let gEmptyRoll := g0.applyEffect p0 emptyRollEff #[]
  let emptyOk :=
    gEmptyFlip.pending == .none &&
    (gEmptyFlip.player p0).life == (g0.player p0).life + 1 &&
    gEmptyRoll.pending == .none &&
    (gEmptyRoll.player p0).life == (g0.player p0).life + 1
  -- (b1) Multi-player `.flipCoin` in APNAP order (p1 wins, p2 loses, p0 wins):
  let multiFlipEff : Effect := {
    body := .player (.flipCoin (.matching .anyPlayer .any))
  }
  let gFlip1 := g0.applyEffect p0 multiFlipEff #[]
  let flip1Ok :=
    gFlip1.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip1.afterRandom == .continueInterpreter p1
  let gFlip2 := mustSupplyIndex gFlip1 0 -- p1 wins
  let flip2Ok :=
    gFlip2.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip2.afterRandom == .continueInterpreter p2
  let gFlip3 := mustSupplyIndex gFlip2 1 -- p2 loses
  let flip3Ok :=
    gFlip3.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip3.afterRandom == .continueInterpreter p0
  let gFlipDone := mustSupplyIndex gFlip3 0 -- p0 wins
  let flipLogs := gFlipDone.log.extract g0.log.size gFlipDone.log.size
  let flipApnapOk :=
    flip1Ok && flip2Ok && flip3Ok &&
    gFlipDone.pending == .none &&
    flipLogs.size == 3 &&
    mentions flipLogs[0]! s!"{(g0.player p1).name} flips a coin and wins" &&
    mentions flipLogs[1]! s!"{(g0.player p2).name} flips a coin and loses" &&
    mentions flipLogs[2]! s!"{(g0.player p0).name} flips a coin and wins"
  -- (b2) Multi-player `.rollDie` in APNAP order (p1 rolls 4, p2 rolls 1, p0 rolls 6):
  let multiRollEff : Effect := {
    body := .player (.rollDie (.matching .anyPlayer .any) 6)
  }
  let gRoll1 := g0.applyEffect p0 multiRollEff #[]
  let roll1Ok :=
    gRoll1.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll1.afterRandom == .continueInterpreter p1
  let gRoll2 := mustSupplyIndex gRoll1 3 -- p1 rolls 4
  let roll2Ok :=
    gRoll2.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll2.afterRandom == .continueInterpreter p2
  let gRoll3 := mustSupplyIndex gRoll2 0 -- p2 rolls 1
  let roll3Ok :=
    gRoll3.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll3.afterRandom == .continueInterpreter p0
  let gRollDone := mustSupplyIndex gRoll3 5 -- p0 rolls 6
  let rollLogs := gRollDone.log.extract g0.log.size gRollDone.log.size
  let rollApnapOk :=
    roll1Ok && roll2Ok && roll3Ok &&
    gRollDone.pending == .none &&
    rollLogs.size == 3 &&
    mentions rollLogs[0]! s!"{(g0.player p1).name} rolls a 6-sided die and gets 4" &&
    mentions rollLogs[1]! s!"{(g0.player p2).name} rolls a 6-sided die and gets 1" &&
    mentions rollLogs[2]! s!"{(g0.player p0).name} rolls a 6-sided die and gets 6"
  mustHold "p32_flipRollEmptyAndApnap" (emptyOk && flipApnapOk && rollApnapOk) &&
  mustHold "p32_flipRollEmptyAndApnap.replay"
    (replayOk #[gEmptyFlip, gEmptyRoll, gFlip1, gFlip2, gFlip3, gFlipDone, gRoll1, gRoll2, gRoll3, gRollDone])

#guard
  -- 2. Departed active flipper/roller during `.flipCoin` and `.rollDie`:
  --    (a) Controller `p1` is ALSO the active flipper/roller and concedes mid-flip/mid-roll:
  --        `p1`'s `.afterRandomIndex` is dropped without resolving/logging `p1`, and remaining
  --        living players (`p2`, `p0`) still flip/roll in APNAP order.
  --    (b) Single-player `.flipCoin` / `.rollDie` for non-controller `p2` (controlled by `p0`):
  --        when `p2` concedes, `.chooseIndex`/`.afterRandom` clear and `.afterRandomIndex` is
  --        dropped without resolving/logging `p2`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let multiFlipEff : Effect := { body := .player (.flipCoin (.matching .anyPlayer .any)) }
  let gF1 := g0.applyEffect p1 multiFlipEff #[]
  let gF2 := mustApplyRaw gF1 p1 .concede
  let f2Ok :=
    gF2.pending == .resolveRandom (.chooseIndex 2) &&
    gF2.afterRandom == .continueInterpreter p2 &&
    !(gF2.log.extract g0.log.size gF2.log.size).any (fun s => mentions s "flips a coin")
  let gF3 := mustSupplyIndex gF2 0
  let f3Ok :=
    gF3.pending == .resolveRandom (.chooseIndex 2) &&
    gF3.afterRandom == .continueInterpreter p0
  let gFDone := mustSupplyIndex gF3 1
  let fLogs := (gFDone.log.extract g0.log.size gFDone.log.size).filter (fun s => mentions s "flips a coin")
  let flipConcedeOk :=
    f2Ok && f3Ok && gFDone.pending == .none &&
    fLogs.size == 2 &&
    mentions fLogs[0]! (g0.player p2).name &&
    mentions fLogs[1]! (g0.player p0).name
  -- Same for `.rollDie`:
  let multiRollEff : Effect := { body := .player (.rollDie (.matching .anyPlayer .any) 6) }
  let gR1 := g0.applyEffect p1 multiRollEff #[]
  let gR2 := mustApplyRaw gR1 p1 .concede
  let r2Ok :=
    gR2.pending == .resolveRandom (.chooseIndex 6) &&
    gR2.afterRandom == .continueInterpreter p2 &&
    !(gR2.log.extract g0.log.size gR2.log.size).any (fun s => mentions s "rolls a 6-sided die")
  let gR3 := mustSupplyIndex gR2 2
  let gRDone := mustSupplyIndex gR3 4
  let rLogs := (gRDone.log.extract g0.log.size gRDone.log.size).filter (fun s => mentions s "rolls a 6-sided die")
  let rollConcedeOk :=
    r2Ok && gRDone.pending == .none &&
    rLogs.size == 2 &&
    mentions rLogs[0]! (g0.player p2).name &&
    mentions rLogs[1]! (g0.player p0).name
  -- (b) Non-controller `p2` concedes during single-player `.flipCoin` / `.rollDie`:
  let p2OnlyFlip : Effect := {
    targets := .player
    body := .player (.flipCoin (.target 0))
  }
  let p2OnlyRoll : Effect := {
    targets := .player
    body := .player (.rollDie (.target 0) 6)
  }
  let gSingleF1 := g0.applyEffect p0 p2OnlyFlip #[.player p2]
  let gSingleFDone := mustApplyRaw gSingleF1 p2 .concede
  let gSingleR1 := g0.applyEffect p0 p2OnlyRoll #[.player p2]
  let gSingleRDone := mustApplyRaw gSingleR1 p2 .concede
  let singleConcedeOk :=
    gSingleFDone.pending == .none &&
    gSingleFDone.afterRandom == .none &&
    !(gSingleFDone.log.extract g0.log.size gSingleFDone.log.size).any (fun s => mentions s "flips a coin") &&
    gSingleRDone.pending == .none &&
    gSingleRDone.afterRandom == .none &&
    !(gSingleRDone.log.extract g0.log.size gSingleRDone.log.size).any (fun s => mentions s "rolls a 6-sided die")
  mustHold "p32_departedFlipperRoller" (flipConcedeOk && rollConcedeOk && singleConcedeOk) &&
  mustHold "p32_departedFlipperRoller.replay"
    (replayOk #[gF1, gF2, gF3, gFDone, gR1, gR2, gR3, gRDone, gSingleF1, gSingleFDone, gSingleR1, gSingleRDone])

#guard
  -- 3. Departed-chooser `[.payAnyLife]` in `stepInterpOptionalWithCost`:
  --    must NOT open `.resolutionChoice chooser (.chooseOption (.payLifeAmount ..))`;
  --    instead runs `onNo` (preserving trailing `.seq` instructions) or skips cleanly when `onNo == .noop`.
  --    (Two-player target spec keeps the effect resolving under CR 608.2b because target 1 `p0` is still legal.)
  let gGone := mustApplyRaw g3Base p2 .concede
  let p0Life0 := (gGone.player p0).life
  let payAnyWithOnNo : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) (.life (.gain .you (.const 2))),
      .life (.gain .you (.const 3))
    ]
  }
  let payAnyNoop : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) .noop,
      .life (.gain .you (.const 4))
    ]
  }
  let gRes1 := gGone.applyEffect p0 payAnyWithOnNo #[.player p2, .player p0]
  let gRes2 := gGone.applyEffect p0 payAnyNoop #[.player p2, .player p0]
  let ok :=
    gRes1.pending == .none &&
    (gRes1.player p0).life == p0Life0 + 5 &&
    gRes2.pending == .none &&
    (gRes2.player p0).life == p0Life0 + 4
  mustHold "p32_departedChooserPayAnyLife" ok &&
  mustHold "p32_departedChooserPayAnyLife.replay" (replayOk #[gGone, gRes1, gRes2])

#guard
  -- 4. `InspectAction.sequentialPicks`:
  --    (a) Distinct `chooser != ctx.controller` is preserved across `sequentialPickStep`
  --        (pick 0 AND pick 1 both prompt `p1`, not `p0`).
  --    (b) Departed chooser (`liveRem.size > 1`) does not prompt departed `p2` and places
  --        remaining inspected cards via `rest`.
  --    (c) `revealUntil` with `.sequentialPicks` and `liveRem.size > 1` places non-hit revealed
  --        cards via `restContsFor liveRem` instead of silently dropping them.
  let g0 := clearLibrary g3Base p0
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA, bearB, elfA]
  let picksSpec : InspectAction :=
    .sequentialPicks #[(.hand .owner, {}), (.graveyard, {})]
  -- (a) Distinct chooser `p1` while `p0` controls the effect:
  let distinctEff : Effect := {
    targets := twoPlayerTargets
    body := .player (.inspectLibrary {
      source := .topCards .you (.const 3) false
      action := picksSpec
      rest := .exile
      chooser := .target 0
    })
  }
  let gPick0 := g0.applyEffect p0 distinctEff #[.player p1, .player p0]
  let (pick0Ok, pick0Card) :=
    match gPick0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 3, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPick1 := mustApply gPick0 p1 (.choosePermanents #[pick0Card])
  let (pick1Ok, pick1Card) :=
    match gPick1.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPickDone := mustApply gPick1 p1 (.choosePermanents #[pick1Card])
  let distinctOk :=
    pick0Ok && pick1Ok &&
    gPickDone.pending == .none &&
    (gPickDone.player p0).hand.contains (gPickDone.followMoved pick0Card) &&
    (gPickDone.player p0).graveyard.contains (gPickDone.followMoved pick1Card) &&
    (gPickDone.objects.filter (fun o => o.zone == .exile && o.owner == p0)).size >= 1
  -- (b) Already-departed chooser `p2` with `liveRem.size == 3 > 1` (target 1 keeps effect legal):
  let gGone := mustApplyRaw g0 p2 .concede
  let gDepPick := gGone.applyEffect p0 distinctEff #[.player p2, .player p0]
  let departedChooserOk :=
    gDepPick.pending == .none &&
    (gDepPick.player p0).library.isEmpty &&
    (gDepPick.objects.filter (fun o => o.zone == .exile &&
      (o.name == bearA.name || o.name == bearB.name || o.name == elfA.name))).size == 3
  -- (c) `revealUntil` 2 creatures with 2 non-hit lands (`landA`, `landB`) interleaved:
  --     top-to-bottom library order: `landA`, `bearA`, `landB`, `bearB` (pushed bottom-up).
  let gRev0 := clearLibrary g2Base p0
  let gRev0 := pushOnTopOfLibrary gRev0 p0 #[bearB, landB, bearA, landA]
  let revUntilEff : Effect := {
    body := .player (.inspectLibrary {
      source := .revealUntil .you (.hasType .creature) (.const 2)
      action := .sequentialPicks #[(.hand .owner, {}), (.exile, {})]
      rest := .graveyard
      chooser := .you
    })
  }
  let gRevP0 := gRev0.applyEffect p0 revUntilEff #[]
  let (revP0Ok, revHit0) :=
    match gRevP0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p0 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gRevDone := mustApply gRevP0 p0 (.choosePermanents #[revHit0])
  let gyNames := (gRevDone.player p0).graveyard.filterMap (fun id => (gRevDone.findObject? id).map (·.name))
  let revUntilOk :=
    revP0Ok &&
    gRevDone.pending == .none &&
    (gRevDone.player p0).hand.contains (gRevDone.followMoved revHit0) &&
    gyNames.contains landA.name &&
    gyNames.contains landB.name
  mustHold "p32_sequentialPicksChooserAndRest" (distinctOk && departedChooserOk && revUntilOk) &&
  mustHold "p32_sequentialPicksChooserAndRest.replay"
    (replayOk #[gPick0, gPick1, gPickDone, gDepPick, gRevP0, gRevDone])

#guard
  -- 5. Multi-spell `.counterStack` (`ifMatchingToBattlefield? = some (.hasType .creature)`)
  --    under CR 616.1 ETB replacement pause:
  --    when spell 1 triggers `Pending.chooseReplacement`, spell 2 stays on the stack until
  --    spell 1's replacement resolves, then spell 2 pauses for its own replacement and enters cleanly.
  let counterBearA : CardDef := {
    bearA with
    name := "P32 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P32 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9101⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9102⟩, counterKind := some .plusOnePlusOne }
  let g0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let g0 := insertObject (insertObject g0 counterBearA p1 .stack) counterBearB p1 .stack
  let spellA := (g0.objects.find? (·.name == counterBearA.name)).get!.id
  let spellB := (g0.objects.find? (·.name == counterBearB.name)).get!.id
  let g0 := g0.changes #[
    .pushStack { objectId := spellA, controller := p1, targets := #[] },
    .pushStack { objectId := spellB, controller := p1, targets := #[] }
  ]
  let counterToBfEff : Effect := {
    body := .stack (.counterStack
      (.inZones { zones := #[.stack], owner := .any } .anyObject)
      (ifMatchingToBattlefield? := some (.hasType .creature)))
  }
  let gPause1 := g0.applyEffect p0 counterToBfEff #[]
  -- Spell 1 paused on CR 616.1; spell 2 must STILL be on the stack (not moved onto battlefield)!
  let pause1Ok :=
    (match gPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause1.permanentsOf p0).isEmpty &&
    gPause1.stack.any (·.objectId == spellB)
  -- Resolve spell 1 with `+1` first -> `(1 + 1) * 2 = 4` counters; spell 2 now pauses!
  let gPause2 := mustApply gPause1 p0 (.chooseReplacement ridAdd)
  let pause2Ok :=
    (match gPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Resolve spell 2 with `×2` first -> `(1 * 2) + 1 = 3` counters!
  let gDone := mustApply gPause2 p0 (.chooseReplacement ridMult)
  let doneOk :=
    gDone.pending == .none &&
    gDone.stack.isEmpty &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && o.status.counterCount .plusOnePlusOne == 3)
  mustHold "p32_multiSpellCounterStackPauseSafe" (pause1Ok && pause2Ok && doneOk) &&
  mustHold "p32_multiSpellCounterStackPauseSafe.replay" (replayOk #[gPause1, gPause2, gDone])

#guard
  -- 6. `RandomRequest.chooseIndex` departure during `RandomIndexAction.attachAuraToRandomPlayer`:
  --    (a) 3 -> 2 living legal players rewrites `.afterRandomIndex` `legalPlayers` & `.chooseIndex 2`
  --        (and restores it cleanly across `runTrampolineLoop` even while `afterRandom != .none`);
  --    (b) 2 -> 1 living legal player auto-attaches to sole remaining player without leaving `.chooseIndex` open;
  --    (c) Departing Aura owner skips `attId` and continues to `restAtts`.
  let aura1Def := curseAuraDef "P32 Curse One"
  let aura2Def := curseAuraDef "P32 Curse Two"
  let attachAllEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      (.matching .anyPlayer .any) (atRandom := true))
  }
  -- (a) 3 -> 2 living legal players: `aura1` starts attached to `p0` so post-departure SBA does not remove it
  let gA0 := addPermanent g3Base aura1Def p0 p0
  let aura1Id := (gA0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let gA0 := gA0.attachAuraToPlayer (gA0.object! aura1Id) p0 (cause := some testCause)
  let gA3 := gA0.applyEffect p0 attachAllEff #[]
  let a3Ok := gA3.pending == .resolveRandom (.chooseIndex 3)
  let gA2 := mustApplyRaw gA3 p1 .concede
  let a2Ok := gA2.pending == .resolveRandom (.chooseIndex 2)
  let gA2Pick1 := mustSupplyIndex gA2 1
  let a2Pick1Ok :=
    gA2Pick1.pending == .none &&
    (gA2Pick1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (b) 2 -> 1 living legal player (`opponents` = `[p1, p2]`): `p1` concedes -> auto-attaches to `p2`!
  let attachOppEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      .opponents (atRandom := true))
  }
  let gB2 := gA0.applyEffect p0 attachOppEff #[]
  let b2Ok := gB2.pending == .resolveRandom (.chooseIndex 2)
  let gB1 := mustApplyRaw gB2 p1 .concede
  let b1Ok :=
    !gB1.over &&
    gB1.pending == .none &&
    (gB1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (c) `aura1` owned by `p1` + `aura2` owned by `p0` (attached to `p0`) in `restAtts`:
  --     when `p1` concedes during `aura1`'s `.chooseIndex`, `aura1` leaves and `restAtts`
  --     continues to `aura2` (opening `.chooseIndex 2` for `[p0, p2]`, and `supplyIndex 1`
  --     attaches `aura2` to `p2`)!
  let gC0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p0 p0
  let aura1CId := (gC0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2Id := (gC0.permanentsOf p0).find? (·.name == aura2Def.name) |>.get!.id
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura1CId) p0 (cause := some testCause)
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura2Id) p0 (cause := some testCause)
  let gC1 := gC0.applyEffect p0 attachAllEff #[]
  let gC2 := mustApplyRaw gC1 p1 .concede
  let c2Ok := gC2.pending == .resolveRandom (.chooseIndex 2)
  let gCDone := mustSupplyIndex gC2 1
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.findObject? aura2Id).any (·.attachedToPlayer == some p2)
  -- (d) Resolving controller `p0` concedes while `p0`'s `aura1` is current and `p1`'s `aura2`
  --     is in `restAtts`: `aura1` leaves, `skipAttachAura` walks `restAtts` to `aura2`, opening
  --     `.chooseIndex 2` for `[p1, p2]`, and `supplyIndex 1` attaches `aura2` to `p2`.
  let gD0 := addPermanent (addPermanent g3Base aura1Def p0 p0) aura2Def p1 p1
  let aura1DId := (gD0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let aura2DId := (gD0.permanentsOf p1).find? (·.name == aura2Def.name) |>.get!.id
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura1DId) p1 (cause := some testCause)
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura2DId) p1 (cause := some testCause)
  let gD1 := gD0.applyEffect p0 attachAllEff #[]
  let gD2 := mustApplyRaw gD1 p0 .concede
  let d2Ok := gD2.pending == .resolveRandom (.chooseIndex 2)
  let gDDone := mustSupplyIndex gD2 1
  let dDoneOk :=
    gDDone.pending == .none &&
    (gDDone.findObject? aura2DId).any (·.attachedToPlayer == some p2)
  -- (e) Resolving controller `p0` concedes while `p1`'s `aura1` is STILL on the battlefield
  --     and `p2`'s `aura2` is in `restAtts`: `aura1`'s `legalPlayers` is re-filtered to `[p1, p2]`
  --     (`.chooseIndex 2`), `supplyIndex 1` attaches `aura1` to `p2` and opens `.chooseIndex 2`
  --     for `aura2`, and `supplyIndex 0` attaches `aura2` to `p1`.
  let gE0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p2 p2
  let aura1EId := (gE0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2EId := (gE0.permanentsOf p2).find? (·.name == aura2Def.name) |>.get!.id
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura1EId) p1 (cause := some testCause)
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura2EId) p2 (cause := some testCause)
  let gE1 := gE0.applyEffect p0 attachAllEff #[]
  let gE2 := mustApplyRaw gE1 p0 .concede
  let e2Ok := gE2.pending == .resolveRandom (.chooseIndex 2)
  let gE3 := mustSupplyIndex gE2 1
  let e3Ok :=
    gE3.pending == .resolveRandom (.chooseIndex 2) &&
    (gE3.findObject? aura1EId).any (·.attachedToPlayer == some p2)
  let gEDone := mustSupplyIndex gE3 0
  let eDoneOk :=
    gEDone.pending == .none &&
    (gEDone.findObject? aura1EId).any (·.attachedToPlayer == some p2) &&
    (gEDone.findObject? aura2EId).any (·.attachedToPlayer == some p1)
  mustHold "p32_chooseIndexAttachAuraRedirect"
    (a3Ok && a2Ok && a2Pick1Ok && b2Ok && b1Ok && c2Ok && cDoneOk &&
      d2Ok && dDoneOk && e2Ok && e3Ok && eDoneOk) &&
  mustHold "p32_chooseIndexAttachAuraRedirect.replay"
    (replayOk #[gA3, gA2, gA2Pick1, gB2, gB1, gC1, gC2, gCDone, gD1, gD2, gDDone, gE1, gE2, gE3, gEDone])

#guard
  -- 7. `.chooseAdditionalSacrifice` when a departing opponent owns caster's sole candidate permanent:
  --    must set `additionalSacrificeAnnounced := true` / `additionalSacrificeIds := #[]` and
  --    continue the CR 601.2b–g ladder past `.afterAdditionalCost` (into `.chooseKicker p0`)
  --    instead of stranding `g.proposedSpell` with `g.pending == .none`.
  let dargoKickerDef : CardDef := {
    name := "P32 Dargo Kicker"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGeneric 1))]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  -- `p0` controls a creature OWNED by `p1` (stolen via Layer 2 control effect):
  let g0 := addPermanent (insertObject g3Base dargoKickerDef p0 (.hand p0)) bearA p1 p1
  let stolenBearId := (g0.permanentsOf p1)[0]!.id
  let g0 := g0.createEffect (.layered (.objects #[stolenBearId]) (.control p0) .indefinite) (cause := some testCause)
  let spellHandId := (g0.player p0).hand.back!
  let gPrompt := mustApply g0 p0 (.cast spellHandId)
  let promptOk :=
    match gPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      spec.candidates == #[stolenBearId] &&
      (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  -- `p1` concedes: `stolenBearId` leaves the game -> candidates become empty ->
  -- proposal advances past `.afterAdditionalCost` to `.chooseKicker p0`!
  let gAfterLeave := mustApplyRaw gPrompt p1 .concede
  let afterLeaveOk :=
    gAfterLeave.pending == .chooseKicker p0 &&
    gAfterLeave.proposedSpell.any fun prop =>
      prop.additionalSacrificeAnnounced && prop.additionalSacrificeIds.isEmpty
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves" (promptOk && afterLeaveOk) &&
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves.replay" (replayOk #[gPrompt, gAfterLeave])

#guard
  -- 8. Non-rewind aborted-proposal cleanup: caster `p0` leaves while Assist helper `p1`
  --    is in `.assistManaWindow` OR `.assistPay _` -> clears `g.pending` and `g.proposedSpell`
  --    without stranding helper `p1`'s prompt!
  let assistSpellDef : CardDef := {
    name := "P32 Assist Spell"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let g0 := insertObject g3Base assistSpellDef p0 (.hand p0)
  let spellId := (g0.player p0).hand.back!
  let gChooseHelper := mustApply g0 p0 (.cast spellId)
  let gHelperMW := mustApply gChooseHelper p0 (.chooseMode 0) -- choose p1
  let mwOpen := gHelperMW.pending == .resolutionChoice p1 (.chooseOption .assistManaWindow)
  -- Case A: caster `p0` concedes during helper `p1`'s `.assistManaWindow`
  let gAbortMW := mustApplyRaw gHelperMW p0 .concede
  let abortMwOk := gAbortMW.pending == .none && gAbortMW.proposedSpell.isNone
  -- Case B: helper finishes mana window, caster finishes 601.2g -> `.assistPay 2`, then caster `p0` concedes
  let gCasterMW := mustApply gHelperMW p1 .decline
  let gHelperPay := mustApply gCasterMW p0 .pay
  let payOpen :=
    match gHelperPay.pending with
    | .resolutionChoice q (.chooseOption (.assistPay _)) => q == p1
    | _ => false
  let gAbortPay := mustApplyRaw gHelperPay p0 .concede
  let abortPayOk := gAbortPay.pending == .none && gAbortPay.proposedSpell.isNone
  mustHold "p32_nonRewindAbortAssistHelperPrompts" (mwOpen && abortMwOk && payOpen && abortPayOk) &&
  mustHold "p32_nonRewindAbortAssistHelperPrompts.replay"
    (replayOk #[gChooseHelper, gHelperMW, gAbortMW, gCasterMW, gHelperPay, gAbortPay])

#guard
  -- 9. Rewind aborted-proposal cleanup: card owner `p1` leaves while living caster `p0` is in
  --    (a) `.flashbackCost`, (b) `.graveyardCastPermission`, (c) `.assistPlayer`,
  --    (d) `.chooseAdditionalSacrifice`, or (e) `.phyrexian` ->
  --    rewinds cleanly (`proposedSpell == none`, `pending == none`) without restoring the stale prompt!
  let grantPlay (g : Game) (cid : ObjectId) : Game :=
    g.createEffect (.playPermission cid { player := p0 }) (cause := some testCause)
  -- Helper: start a real `proposalScope` for a card owned by `p1` cast from exile by `p0`
  let assistDef : CardDef := {
    name := "P32 Stolen Assist"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gAs0 := insertObject g3Base assistDef p1 .exile
  let asCid := (gAs0.objects.find? (·.name == assistDef.name)).get!.id
  let gAs0 := grantPlay gAs0 asCid
  let gAsPrompt := mustApply gAs0 p0 (.cast asCid)
  let asPromptOk :=
    match gAsPrompt.pending with
    | .resolutionChoice q (.chooseOption (.assistPlayer _)) => q == p0
    | _ => false
  -- (a) `.flashbackCost` on a `proposalScope` for `p1`-owned card
  let fbOpts := #[CostSpec.ofMana (ManaCost.ofGeneric 1), CostSpec.ofMana (ManaCost.ofGeneric 2)]
  let gFbPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.flashbackCost fbOpts))))
  let gFbRewind := mustApplyRaw gFbPrompt p1 .concede
  let fbRewindOk := gFbRewind.pending == .none && gFbRewind.proposedSpell.isNone
  -- (b) `.graveyardCastPermission` on a `proposalScope` for `p1`-owned card
  let gyOpts : Array GyCastOption := #[.flashback (CostSpec.ofMana (ManaCost.ofGeneric 1)), .escape (CostSpec.ofMana (ManaCost.ofGeneric 2))]
  let gGyPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission gyOpts))))
  let gGyRewind := mustApplyRaw gGyPrompt p1 .concede
  let gyRewindOk := gGyRewind.pending == .none && gGyRewind.proposedSpell.isNone
  -- (c) `.assistPlayer`
  let gAsRewind := mustApplyRaw gAsPrompt p1 .concede
  let asRewindOk := asPromptOk && gAsRewind.pending == .none && gAsRewind.proposedSpell.isNone
  -- (d) `.chooseAdditionalSacrifice`: Dargo-style card owned by `p1` in exile with play permission for `p0`
  let dargoDef : CardDef := {
    name := "P32 Stolen Dargo"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  let gSac0 := addPermanent (insertObject g3Base dargoDef p1 .exile) bearA p0 p0
  let sacCid := (gSac0.objects.find? (·.name == dargoDef.name)).get!.id
  let gSac0 := grantPlay gSac0 sacCid
  let gSacPrompt := mustApply gSac0 p0 (.cast sacCid)
  let sacPromptOk :=
    match gSacPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  let gSacRewind := mustApplyRaw gSacPrompt p1 .concede
  let sacRewindOk := sacPromptOk && gSacRewind.pending == .none && gSacRewind.proposedSpell.isNone
  -- (e) `.phyrexian`: Phyrexian-cost card owned by `p1` in exile with play permission for `p0`
  let phyrDef : CardDef := {
    name := "P32 Stolen Phyrexian"
    manaCost := { symbols := #[.phyrexian .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPh0 := insertObject g3Base phyrDef p1 .exile
  let phCid := (gPh0.objects.find? (·.name == phyrDef.name)).get!.id
  let gPh0 := grantPlay gPh0 phCid
  let gPhPrompt := mustApply gPh0 p0 (.cast phCid)
  let phPromptOk :=
    match gPhPrompt.pending with
    | .resolutionChoice q (.chooseBool _ _ _ _ (.phyrexian _) _ _) => q == p0
    | _ => false
  let gPhRewind := mustApplyRaw gPhPrompt p1 .concede
  let phRewindOk := phPromptOk && gPhRewind.pending == .none && gPhRewind.proposedSpell.isNone
  mustHold "p32_rewindAbortedProposalPrompts"
    (fbRewindOk && gyRewindOk && asRewindOk && sacRewindOk && phRewindOk) &&
  mustHold "p32_rewindAbortedProposalPrompts.replay"
    (replayOk #[gFbPrompt, gFbRewind, gGyPrompt, gGyRewind, gAsPrompt, gAsRewind,
      gSacPrompt, gSacRewind, gPhPrompt, gPhRewind])

#guard
  -- 10. `.assistPlayer` empty candidates (`live` vs `abortedProp`) + `isProposalPromptFor`:
  --     (a) Live proposal where sole remaining Assist candidate `p1` leaves: sets assist flags
  --         and advances past `.afterPhyrexian` to `.activateManaAbilities p0` instead of stranding `proposedSpell`.
  --     (b) Aborted proposal + empty `.assistPlayer` candidates (`p1` is BOTH card owner AND sole
  --         candidate): `abortedProp` is tested FIRST -> stops cleanly (`proposedSpell == none`,
  --         `pending == none`) without continuing into payment!
  --     (c) `isProposalPromptFor` matches caster-owned prompts iff `q == caster` and matches
  --         helper-owned `.assistManaWindow` / `.assistPay _` even when `q != caster`.
  let assistDef : CardDef := {
    name := "P32 Assist Empty Cands"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  -- (a) Live proposal with `cands == #[p1]` while `p2` keeps the game alive:
  let gLive0 := insertObject g3Base assistDef p0 (.hand p0)
  let liveCid := (gLive0.player p0).hand.back!
  let gLiveP := mustApply gLive0 p0 (.cast liveCid)
  let gLiveSole := gLiveP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gLiveAfter := mustApplyRaw gLiveSole p1 .concede
  let liveEmptyOk :=
    !gLiveAfter.over &&
    gLiveAfter.pending == .activateManaAbilities p0 &&
    gLiveAfter.proposedSpell.any fun prop =>
      prop.assistAnnounced && prop.assistedBy?.isNone && prop.assistPaymentDone
  -- (b) Aborted proposal + empty `cands'` (`p1` owns the card AND is sole candidate in `#[p1]`):
  let gAb0 := insertObject g3Base assistDef p1 .exile
  let abCid := (gAb0.objects.find? (·.name == assistDef.name)).get!.id
  let gAb0 := gAb0.createEffect (.playPermission abCid { player := p0 }) (cause := some testCause)
  let gAbP := mustApply gAb0 p0 (.cast abCid)
  let gAbSole := gAbP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gAbAfter := mustApplyRaw gAbSole p1 .concede
  let abortEmptyOk :=
    !gAbAfter.over &&
    gAbAfter.pending == .none &&
    gAbAfter.proposedSpell.isNone
  -- (c) `isProposalPromptFor` unit check:
  let dummySpec : ObjectChoiceSpec := {
    candidates := #[⟨1⟩]
    prompt := "sac"
    policy := .range 0 1 true
    defaultPick := .decline
    action := .chooseAdditionalSacrifice ⟨1⟩
  }
  let phyrChoice : ResolutionChoice := .chooseBool "p" none 1 .accept (.phyrexian .red) none {}
  let isPropOk :=
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseObjects dummySpec)) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseObjects dummySpec)) &&
    isProposalPromptFor p0 (.resolutionChoice p0 phyrChoice) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 phyrChoice) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.flashbackCost #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.flashbackCost #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.graveyardCastPermission #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPlayer #[p1]))) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption .assistManaWindow)) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPay 2)))
  mustHold "p32_assistEmptyAndIsProposalPromptFor" (liveEmptyOk && abortEmptyOk && isPropOk) &&
  mustHold "p32_assistEmptyAndIsProposalPromptFor.replay" (replayOk #[gLiveSole, gLiveAfter, gAbSole, gAbAfter])

end Part32G1

end Phase32Regressions

end Mtg.Engine.EventTests
