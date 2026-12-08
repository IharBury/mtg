import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 35 Regressions (Defect #42):
- `LibrarySearch.finishLibrarySearch` `.hand` arm pause-safe `StepOutcome`
  delivery via `WorkStep.finishSearchAfterPlace` across CR 616.1 replacement pauses
- `Interpreter/Player.execSearchLibrary` empty-evaluation & departed-player skipping
  for `spec.searcher` and explicit `spec.zones.owner` (`.ofPlayer` / `.matching`)
- `State/PlayerReducers.applyPlayerManaEvent` `.manaEmptied` (`keptColorless := true`)
  bounds-proven unit conversion and deterministic replay -/
section Phase35Regressions

namespace Part35G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P35 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P35 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P35 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def landA : CardDef := { name := "P35 Plains A", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P35 Island B", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part35 apply failed: {e}"

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def shuffledPlayersSince (g : Game) (startIdx : Nat) : Array PlayerId :=
  (g.events.extract startIdx g.events.size).filterMap fun ev =>
    match ev with
    | .rules _ (.player (.shuffled p _)) _ _ => some p
    | _ => none

private def searchedCountSince (g : Game) (startIdx : Nat) : Nat :=
  ((g.events.extract startIdx g.events.size).filter fun ev =>
    match ev with
    | .rules _ (.player (.searched ..)) _ _ => true
    | _ => false).size

private def topBindCloseOverride? (g : Game) : Option StepOutcome :=
  g.tasks.findSome? fun tf =>
    match tf with
    | .interp st =>
      st.stack.findSome? fun cont =>
        match cont with
        | .bindClose _ _ _ _ ov? => ov?
        | _ => none
    | _ => none

#guard
  -- 1. `finishLibrarySearch` `.hand` arm under CR 616.1 replacement pause:
  --    moving card 1 (`id1` on stack) pauses on `Pending.chooseReplacement` BEFORE card 2 (`id2`
  --    in library) moves to hand, BEFORE any `StepOutcome` is delivered to an enclosing
  --    `.bindClose`, and BEFORE `shuffleSearch` runs. Once the replacement choice resolves,
  --    `WorkStep.finishSearchAfterPlace` delivers the post-move `movedToHand` (`#[id2']`)
  --    `StepOutcome` ahead of `shuffleSearch`, and the bound follow-up observes `#[id2']`
  --    (verified for both `shufflesLibrary := true` and `shufflesLibrary := false`).
  let g0 := pushOnTopOfLibrary g2Base p0 #[landA, landB]
  let g0 := insertObject (insertObject g0 bearA p0 .stack (some p0)) bearB p0 (.library p0)
  let id1 := (g0.objects.find? (·.name == bearA.name)).get!.id
  let id2 := (g0.objects.find? (·.name == bearB.name)).get!.id
  let ridA : ReplacementId := { kind := .flashbackExile, object := some id1 }
  let ridB : ReplacementId := { kind := .beamMeUpExile, object := some id1 }
  let g1 :=
    (g0.createEffect (.replacement {
        id := ridA, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)
  let v0 : VarId := ⟨0⟩
  let followUp : Instruction :=
    .ifCond (.stepSucceeded v0)
      (.seq #[
        .life (.gain .you (.count (.stepObjects v0))),
        .moveZone (.stepObjects v0) .exile .exile
      ])
      .noop
  let interpSt : InterpState := {
    ctx := { controller := p0, oneShotEffectId := ⟨950⟩ }
    stack := #[.bindClose v0 g1.events.size ⟨950⟩ followUp none]
  }
  let gArmed := g1.change (.pushTask (.interp interpSt))
  let life0 := (gArmed.player p0).life
  let startIdx := gArmed.events.size
  -- (a) `shufflesLibrary := true`:
  let gPaused := gArmed.finishLibrarySearch p0 #[id1, id2] .hand none "card" (shufflesLibrary := true)
  let pausedOk :=
    (match gPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridA && cs.contains ridB
     | _ => false) &&
    (gPaused.findObject? id2).any (·.zone == .library p0) &&
    (topBindCloseOverride? gPaused).isNone &&
    (shuffledPlayersSince gPaused startIdx).isEmpty &&
    (gPaused.player p0).life == life0
  let gAfterRepl := mustApplyRaw gPaused p0 (.chooseReplacement ridA)
  let id2InHand? := gAfterRepl.followMovedToZone? id2 (· == .hand p0)
  let afterReplOk :=
    (match gAfterRepl.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gAfterRepl.followMovedToZone? id1 (· == .exile)).isSome &&
    (match id2InHand?, topBindCloseOverride? gAfterRepl with
     | some obj2, some ov =>
       ov.objects == #[obj2.id] && ov.movedCount == 1 && ov.succeeded
     | _, _ => false) &&
    (gAfterRepl.player p0).life == life0
  let gDone := mustApplyRaw gAfterRepl p0 (.supplyOrder (gAfterRepl.player p0).library)
  let doneOk :=
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p0] &&
    (gDone.player p0).life == life0 + 1 &&
    (match id2InHand? with
     | some obj2 => (gDone.followMovedToZone? obj2.id (· == .exile)).isSome
     | none => false) &&
    !(gDone.player p0).hand.any (fun id => (gDone.findObject? id).any (·.name == bearB.name))
  -- (b) `shufflesLibrary := false`:
  let gPausedNoShuf := gArmed.finishLibrarySearch p0 #[id1, id2] .hand none "card" (shufflesLibrary := false)
  let pausedNoShufOk :=
    (match gPausedNoShuf.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridA && cs.contains ridB
     | _ => false) &&
    (topBindCloseOverride? gPausedNoShuf).isNone
  let gDoneNoShuf := mustApplyRaw gPausedNoShuf p0 (.chooseReplacement ridA)
  let doneNoShufOk :=
    gDoneNoShuf.pending == .none &&
    (shuffledPlayersSince gDoneNoShuf startIdx).isEmpty &&
    (gDoneNoShuf.player p0).life == life0 + 1 &&
    (gDoneNoShuf.objects.any fun o => o.name == bearB.name && o.zone == .exile)
  mustHold "p35_finishLibrarySearchHandPause"
    (pausedOk && afterReplOk && doneOk && pausedNoShufOk && doneNoShufOk) &&
  mustHold "p35_finishLibrarySearchHandPause.replay"
    (replayOk #[gPaused, gAfterRepl, gDone, gPausedNoShuf, gDoneNoShuf])

#guard
  -- 2. `Interpreter/Player.execSearchLibrary`:
  --    (a) Empty-evaluating `spec.searcher` (`noPlayer`) or departed `spec.searcher` (`p1`) skips
  --        cleanly without falling back to `ctx.controller` (`p0`).
  --    (b) Explicit `spec.zones.owner` (`.ofPlayer noPlayer`, `.ofPlayer p1Owner`, or empty
  --        `.matching`) skips cleanly without falling back to `searcher` (`p0`), both with
  --        `searcherOverride? = none` and `searcherOverride? = some p0`.
  --    (c) Departed `searcherOverride? = some p1` skips cleanly.
  --    (d) `.any` still defaults `libOwner` to `searcher`, and explicit living `.ofPlayer`
  --        searches that opponent's library.
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary g3Base p0 #[bearA, landA]) p2 #[bearB, landB]
  let g0 := insertObject g0 elfA p1 .exile
  let p1ExileId := (g0.objects.find? (fun o => o.zone == .exile && o.owner == p1)).get!.id
  let gGone := mustApplyRaw g0 p1 .concede
  let ctx : InterpCtx := {
    controller := p0
    targets := #[Target.card p1ExileId, Target.player p2]
    oneShotEffectId := ⟨951⟩
  }
  let p1Owner : PlayerExpr := .ownerOf (.target 0)
  let mkSearch (searcher : PlayerExpr) (owner : ZoneOwnerSpec) : Instruction :=
    .player (.searchLibrary {
      searcher
      zones := { zones := #[.library], owner }
      filter := .hasType .creature
      count := .upTo (.const 1)
      dest := .hand .owner
      shuffle := true
    })
  let startIdx := gGone.events.size
  let gEmptySearcher := (gGone.runInstruction ctx (mkSearch noPlayer .any)).runUntilIdleOrPrompt 0
  let gDepSearcher := (gGone.runInstruction ctx (mkSearch p1Owner .any)).runUntilIdleOrPrompt 0
  let gEmptyOwner := (gGone.runInstruction ctx (mkSearch .you (.ofPlayer noPlayer))).runUntilIdleOrPrompt 0
  let gDepOwner := (gGone.runInstruction ctx (mkSearch .you (.ofPlayer p1Owner))).runUntilIdleOrPrompt 0
  let gEmptyMatching := (gGone.runInstruction ctx
    (mkSearch .you (.matching { relation := .anyPlayer, pred := .isMonarch }))).runUntilIdleOrPrompt 0
  let env := gGone.interpEnv ctx
  let gDepOverride := gGone.execSearchLibrary env ctx {
    searcher := .you
    zones := { zones := #[.library], owner := .any }
    filter := .hasType .creature
    count := .upTo (.const 1)
    dest := .hand .owner
    shuffle := true
  } (searcherOverride? := some p1)
  let gLiveOverrideEmptyOwner := gGone.execSearchLibrary env ctx {
    searcher := .you
    zones := { zones := #[.library], owner := .ofPlayer noPlayer }
    filter := .hasType .creature
    count := .upTo (.const 1)
    dest := .hand .owner
    shuffle := true
  } (searcherOverride? := some p0)
  let skippedStates := #[gEmptySearcher, gDepSearcher, gEmptyOwner, gDepOwner,
    gEmptyMatching, gDepOverride, gLiveOverrideEmptyOwner]
  let allSkippedOk := skippedStates.all fun g =>
    g.pending == .none && searchedCountSince g startIdx == 0
  -- Positive controls: `.any` searches `p0`'s library (`bearA`), `.ofPlayer (.target 1)` searches `p2`'s (`bearB`).
  let gAnyOk := (gGone.runInstruction ctx (mkSearch .you .any)).runUntilIdleOrPrompt 0
  let anyPromptOk :=
    match gAnyOk.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      spec.candidates.any (fun id => (gAnyOk.findObject? id).any (·.name == bearA.name)) &&
      !spec.candidates.any (fun id => (gAnyOk.findObject? id).any (·.name == bearB.name))
    | _ => false
  let gP2Lib := (gGone.runInstruction ctx (mkSearch .you (.ofPlayer (.target 1)))).runUntilIdleOrPrompt 0
  let p2PromptOk :=
    match gP2Lib.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      spec.candidates.any (fun id => (gP2Lib.findObject? id).any (·.name == bearB.name)) &&
      !spec.candidates.any (fun id => (gP2Lib.findObject? id).any (·.name == bearA.name))
    | _ => false
  mustHold "p35_execSearchLibraryEmptyAndDepartedSkip" (allSkippedOk && anyPromptOk && p2PromptOk) &&
  mustHold "p35_execSearchLibraryEmptyAndDepartedSkip.replay"
    (replayOk (skippedStates ++ #[gAnyOk, gP2Lib]))

#guard
  -- 3. `State/PlayerReducers.applyPlayerManaEvent` `.manaEmptied` with `keptColorless := true`
  --    and non-empty `units`: bounds-proven `acc.set` converts only the specified units to
  --    `.colorless` (handling duplicate entries and safely ignoring absent units) with `replayOk`.
  let uR : ManaUnit := { mana := .colored .red }
  let uG : ManaUnit := { mana := .colored .green }
  let uU : ManaUnit := { mana := .colored .blue }
  let g1 := g2Base.record (GameEvent.manaAdded g2Base.turnNumber p0 #[uR, uR, uG] (cause := some testCause))
  let g2 := g1.record (GameEvent.manaEmptied g1.turnNumber p0 #[uR, uU] true (cause := some testCause))
  let poolUnits := (g2.player p0).manaPool.units
  let ok :=
    poolUnits.size == 3 &&
    (poolUnits.filter (·.mana == .colorless)).size == 1 &&
    (poolUnits.filter (·.mana == .colored .red)).size == 1 &&
    (poolUnits.filter (·.mana == .colored .green)).size == 1
  mustHold "p35_manaEmptiedKeptColorless" ok &&
  mustHold "p35_manaEmptiedKeptColorless.replay" (replayOk #[g1, g2])

end Part35G1

end Phase35Regressions

end Mtg.Engine.EventTests
