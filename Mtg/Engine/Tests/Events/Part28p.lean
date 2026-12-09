import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 37 Regressions — Part A (Defect #44):
- `Library.drawPaused` covering `OptionChoiceKind.miracleReveal` across multi-card draws
  and `beginRecruit`
- `ResolutionChoices/Option.lean` `.drawUpTo` pause-safety across Miracle and `replaceDraw`
- `ResolutionChoices/Option.lean` post-move `finishResolutionChoice` on `.tapOrUntap` and
  `.searchHandOrGraveyard`, plus `LibrarySearch` `.handOrGraveyard` `stillInGame` / empty-`ids`
  parity
- Pause-safe `Entering.returnExiledOnOpponentMonarch` across CR 616.1 ETB replacement pauses
- Multi-override `bindClose` + `.choose .cardName` `StepOutcome.chosenName?` retention
- `stepInterpChooseModes` / `stepInterpForEach` (`.chosenObjects`) empty & departed chooser skips
- `stepOnePerTypeKeep` departure safety & `deliverInterpDecline` `hasRemainingWork`
- `putLookedAndRest` `secondTake?` non-controller chooser preservation
- `deliverInterpDecline` `.payManaXStep` `onNo` delivery & `execStackWithConts`
  `chooseOne = true` `.copyStackObject` preserving `nonlegendary` / `enterMods?` -/
section Phase37RegressionsA

namespace Part37A

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P37 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P37 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P37 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def artA : CardDef := { name := "P37 Relic A", manaCost := ManaCost.ofGeneric 1, types := #[.artifact] }
private def artB : CardDef := { name := "P37 Relic B", manaCost := ManaCost.ofGeneric 1, types := #[.artifact] }
private def landA : CardDef := { name := "P37 Plains A", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P37 Island B", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def miracleCard : CardDef := {
  name := "P37 Miracle Spell"
  manaCost := ManaCost.ofGeneric 5
  types := #[.sorcery]
  keywords := #[.miracle (CostSpec.ofMana (ManaCost.ofColors [.blue]))]
  spellAbility := some { effect := { body := .life (.gain .you (.const 1)) } }
}

private def legCreatureA : CardDef := {
  creature "P37 Legend A" (ManaCost.ofGeneric 3) #[.human] 3 3 with
  supertypes := #[.legendary]
}

private def legCreatureB : CardDef := {
  creature "P37 Legend B" (ManaCost.ofGeneric 3) #[.human] 4 4 with
  supertypes := #[.legendary]
}

private def etbLifeWatcher : CardDef := {
  name := "P37 ETB Watcher"
  manaCost := ManaCost.ofGeneric 1
  types := #[.enchantment]
  triggeredAbilities := #[{
    word := .whenever
    pattern := .zoneChange (.all #[.hasType .creature, .controlledBy .you]) .any .battlefield
    effect := { body := .life (.gain .you (.const 2)) }
  }]
}

private def noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part37A apply failed: {e}"

private def settle (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || (g.pending == .none && g.stack.isEmpty) then g
    else settle (applyIdle g) n

private def withFreshTurn (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def shuffledPlayersSince (g : Game) (startIdx : Nat) : Array PlayerId :=
  (g.events.extract startIdx g.events.size).filterMap fun ev =>
    match ev with
    | .rules _ (.player (.shuffled p _)) _ _ => some p
    | _ => none

private def topBindCloseOverride? (g : Game) : Option StepOutcome :=
  g.tasks.findSome? fun tf =>
    match tf with
    | .interp st =>
      st.stack.findSome? fun cont =>
        match cont with
        | .bindClose _ _ _ _ ov? => ov?
        | _ => none
    | _ => none

private def putSpellOnStack (g : Game) (caster : PlayerId) (card : CardDef) : Game × ObjectId :=
  let g1 := insertObject g card caster (.hand caster)
  let cid := (g1.player caster).hand.back!
  let (g2, sid) := g1.move cid .stack (some caster) (verb := some .cast) (actor := some caster)
    (cause := some testCause)
  let g3 := g2.change (.pushStack {
    objectId := sid, controller := caster, targets := #[], targetsAnnounced := true })
  (g3, sid)

#guard
  -- 1. `Library.drawPaused` covers `OptionChoiceKind.miracleReveal`:
  --    (a) Multi-card `g.draw p0 2` pauses after card #1 triggers Miracle instead of drawing card #2;
  --        answering Miracle resumes and draws card #2, then stacks the Miracle trigger.
  --    (b) `g.beginRecruit p0` pauses on Miracle instead of overwriting `g.pending` with the
  --        recruit discard prompt; declining Miracle opens the recruit discard prompt.
  let g0 := pushOnTopOfLibrary (withFreshTurn g2Base p0) p0 #[bearA, miracleCard]
  let g0 := g0.change (.pending .none)
  let gDrawPaused := g0.draw p0 2 (cause := some testCause)
  let drawPausedOk :=
    gDrawPaused.drawPaused &&
    (match gDrawPaused.pending with
     | .resolutionChoice q (.chooseOption (.miracleReveal _ _)) => q == p0
     | _ => false) &&
    (gDrawPaused.player p0).hand.size == 1 &&
    (gDrawPaused.player p0).hand.any (fun id => (gDrawPaused.findObject? id).any (·.name == miracleCard.name))
  let gDrawDone := mustApplyRaw gDrawPaused p0 (.chooseMode 0)
  let drawDoneOk :=
    !gDrawDone.drawPaused &&
    (gDrawDone.player p0).hand.size == 2 &&
    (gDrawDone.player p0).hand.any (fun id => (gDrawDone.findObject? id).any (·.name == bearA.name)) &&
    gDrawDone.stack.any (fun e =>
      match e.delayedTrigger with
      | some (.miracleCast _ _, _) => true
      | _ => false)
  let gRecPaused := g0.beginRecruit p0
  let recPausedOk :=
    gRecPaused.drawPaused &&
    (match gRecPaused.pending with
     | .resolutionChoice q (.chooseOption (.miracleReveal _ _)) => q == p0
     | _ => false) &&
    (gRecPaused.player p0).hand.size == 1
  let gRecAfter := mustApplyRaw gRecPaused p0 .decline
  let recAfterOk :=
    match gRecAfter.pending with
    | .resolutionChoice q (.chooseObjects { action := .discardChain _ true _ _, .. }) => q == p0
    | _ => false
  mustHold "p37_miracleDrawPaused" (drawPausedOk && drawDoneOk && recPausedOk && recAfterOk) &&
  mustHold "p37_miracleDrawPaused.replay" (replayOk #[gDrawPaused, gDrawDone, gRecPaused, gRecAfter])

#guard
  -- 2. `ResolutionChoices/Option.lean` `.drawUpTo` pause-safety across both Miracle and `replaceDraw`:
  --    When `p0` chooses to draw 2 cards and card #1 pauses, `p1`'s `.drawUpTo` prompt is deferred
  --    via `PostStep.continueDrawUpTo` until `p0` finishes drawing, rather than clobbering `g.pending`.
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (withFreshTurn g2Base p0) p0 #[bearA, miracleCard]) p1 #[bearB, elfA]
  let g0 := g0.change (.pending .none)
  let ctx : InterpCtx := { controller := p0, oneShotEffectId := ⟨970⟩ }
  let drawUpToInstr : Instruction :=
    .player (.drawCards (.matching .anyPlayer .any) (.const 2) true)
  -- (a) Miracle pause inside `.drawUpTo`:
  let gStartM := (g0.runInstruction ctx drawUpToInstr).runUntilIdleOrPrompt 0
  let gMidM := mustApplyRaw gStartM p0 (.chooseMode 2)
  let midMiracleOk :=
    gMidM.drawPaused &&
    (match gMidM.pending with
     | .resolutionChoice q (.chooseOption (.miracleReveal _ _)) => q == p0
     | _ => false) &&
    (gMidM.player p0).hand.size == 1
  let gAfterM := mustApplyRaw gMidM p0 .decline
  let afterMiracleOk :=
    (gAfterM.player p0).hand.size == 2 &&
    (match gAfterM.pending with
     | .resolutionChoice q (.chooseOption (.drawUpTo 2 rem _ _)) => q == p1 && rem.isEmpty
     | _ => false)
  let gEndM := mustApplyRaw gAfterM p1 (.chooseMode 1)
  let endMiracleOk :=
    (gEndM.player p1).hand.size == 1 &&
    gEndM.pending == .none
  -- (b) Reveal-until draw replacement (`ModeChoiceTarget.replaceDraw`) pause inside `.drawUpTo`:
  let gR0 := pushOnTopOfLibrary (pushOnTopOfLibrary (withFreshTurn g2Base p0) p0 #[bearA, landA]) p1 #[bearB, elfA]
  let gR0 := gR0.change (.pending .none)
  let replId : ReplacementId := { kind := .replaceDrawWithRevealUntil, object := none }
  let gR0 := gR0.createEffect (.replacement {
      id := replId, source := none, controller := some p0, affectedPlayer := p0,
      kind := .replaceDrawWithRevealUntil p0 true }) (cause := some testCause)
  let gStartR := (gR0.runInstruction ctx drawUpToInstr).runUntilIdleOrPrompt 0
  let gMidR := mustApplyRaw gStartR p0 (.chooseMode 1)
  let midReplOk :=
    gMidR.drawPaused &&
    (match gMidR.pending with
     | .resolutionChoice q (.chooseOption (.mode (.replaceDraw true ..) _ _)) => q == p0
     | _ => false)
  let gAfterR := mustApplyRaw gMidR p0 .decline
  let afterReplOk :=
    (gAfterR.player p0).hand.size == 1 &&
    (match gAfterR.pending with
     | .resolutionChoice q (.chooseOption (.drawUpTo 2 rem _ _)) => q == p1 && rem.isEmpty
     | _ => false)
  let gEndR := mustApplyRaw gAfterR p1 (.chooseMode 1)
  let endReplOk := (gEndR.player p1).hand.size == 1
  mustHold "p37_drawUpToPaused"
    (midMiracleOk && afterMiracleOk && endMiracleOk && midReplOk && afterReplOk && endReplOk) &&
  mustHold "p37_drawUpToPaused.replay"
    (replayOk #[gStartM, gMidM, gAfterM, gEndM, gStartR, gMidR, gAfterR, gEndR])

#guard
  -- 3. Post-move `finishResolutionChoice` on `.tapOrUntap` & `.searchHandOrGraveyard`,
  --    plus `LibrarySearch` `.handOrGraveyard` `stillInGame` / empty-`ids` parity:
  --    (a) `.tapOrUntap` taps (mode 0) or untaps (mode 1) BEFORE the next `.seq` step evaluates.
  --    (b) `.searchHandOrGraveyard` places the card and shuffles BEFORE `.bindClose` follow-up runs.
  --    (c) `finishLibrarySearch` `.handOrGraveyard` delivers `succeeded := false` when `ids.isEmpty`
  --        (`exileRest := true`), and skips prompting a departed `searcher` while shuffling `libOwner`.
  let g0 := addPermanent g2Base bearA p0 p0
  let bearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let ctx : InterpCtx := { controller := p0, oneShotEffectId := ⟨971⟩ }
  let tapSeq : Instruction := .seq #[
    .permanent (.tapOrUntap (.inZones .battlefield (.hasType .creature))),
    .ifCond (.exists (.filter (.inZones .battlefield (.hasType .creature)) (.tapped true)))
      (.life (.gain .you (.const 5))) .noop
  ]
  let life0 := (g0.player p0).life
  let gTapPrompt := (g0.runInstruction ctx tapSeq).runUntilIdleOrPrompt 0
  let gTapDone := mustApplyRaw gTapPrompt p0 (.chooseMode 0)
  let tapOk :=
    (gTapDone.object! bearId).status.tapped &&
    (gTapDone.player p0).life == life0 + 5
  let gTapped := g0.becomeTapped (g0.object! bearId) (cause := some testCause)
  let untapSeq : Instruction := .seq #[
    .permanent (.tapOrUntap (.inZones .battlefield (.hasType .creature))),
    .ifCond (.exists (.filter (.inZones .battlefield (.hasType .creature)) (.tapped false)))
      (.life (.gain .you (.const 5))) .noop
  ]
  let gUntapPrompt := (gTapped.runInstruction ctx untapSeq).runUntilIdleOrPrompt 0
  let gUntapDone := mustApplyRaw gUntapPrompt p0 (.chooseMode 1)
  let untapOk :=
    !(gUntapDone.object! bearId).status.tapped &&
    (gUntapDone.player p0).life == life0 + 5
  -- (b) `.searchHandOrGraveyard`:
  let gS0 := pushOnTopOfLibrary g2Base p0 #[landA, landB, bearB]
  let v0 : VarId := ⟨0⟩
  let searchHgInstr : Instruction := .bind v0
    (.player (.searchLibrary {
      searcher := .you
      zones := { zones := #[.library], owner := .any }
      filter := .hasType .creature
      count := .upTo (.const 1)
      dest := .hand .controller
      altDest? := some (.graveyard, {})
      shuffle := true
    }))
    (.ifCond (.stepSucceeded v0) (.life (.gain .you (.const 4))) .noop)
  let gSPrompt := (gS0.runInstruction ctx searchHgInstr).runUntilIdleOrPrompt 0
  let foundId := (gS0.objects.find? (·.name == bearB.name)).get!.id
  let gSHgChoice := mustApplyRaw gSPrompt p0 (.choosePermanents #[foundId])
  let gSHandShuffle := mustApplyRaw gSHgChoice p0 (.chooseMode 0)
  let handBeforeShufOk :=
    (match gSHandShuffle.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gSHandShuffle.player p0).hand.any (fun id => (gSHandShuffle.findObject? id).any (·.name == bearB.name)) &&
    (gSHandShuffle.player p0).life == life0
  let gSHandDone := mustApplyRaw gSHandShuffle p0 (.supplyOrder (gSHandShuffle.player p0).library)
  let handAfterShufOk :=
    (gSHandDone.player p0).life == life0 + 4 &&
    gSHandDone.pending == .none
  let gSGyShuffle := mustApplyRaw gSHgChoice p0 (.chooseMode 1)
  let gyBeforeShufOk :=
    (match gSGyShuffle.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gSGyShuffle.player p0).graveyard.any (fun id => (gSGyShuffle.findObject? id).any (·.name == bearB.name)) &&
    (gSGyShuffle.player p0).life == life0
  let gSGyDone := mustApplyRaw gSGyShuffle p0 (.supplyOrder (gSGyShuffle.player p0).library)
  let gyAfterShufOk := (gSGyDone.player p0).life == life0 + 4
  -- (c) `LibrarySearch.finishLibrarySearch` `.handOrGraveyard` empty-`ids` + departed searcher:
  let interpSt : InterpState := {
    ctx := { controller := p0, oneShotEffectId := ⟨972⟩ }
    stack := #[.bindClose v0 gS0.events.size ⟨972⟩ .noop none]
  }
  let gArmed := (gS0.change (.pending .none)).change (.pushTask (.interp interpSt))
  let gEmptyIds := gArmed.finishLibrarySearch p0 #[] .handOrGraveyard none "card"
    (shufflesLibrary := false) (exileRest := true)
  let emptyIdsOk :=
    match topBindCloseOverride? gEmptyIds with
    | some ov => ov.objects.isEmpty && ov.movedCount == 0 && !ov.succeeded
    | none => false
  let gDep0 := pushOnTopOfLibrary g3Base p2 #[landA, landB, bearB]
  let p2BearId := (gDep0.objects.find? (·.name == bearB.name)).get!.id
  let gDep1 := (mustApplyRaw gDep0 p1 .concede).change (.pending .none)
  let gDepRes := gDep1.finishLibrarySearch p1 #[p2BearId] .handOrGraveyard none "card"
    (shufflesLibrary := true) (libraryOwner? := some p2) (searcher? := some p1)
  let depSearcherOk :=
    match gDepRes.pending with
    | .resolveRandom (.shuffleLibrary q) => q == p2
    | _ => false
  mustHold "p37_tapOrUntapAndSearchHandOrGraveyard"
    (tapOk && untapOk && handBeforeShufOk && handAfterShufOk && gyBeforeShufOk && gyAfterShufOk &&
      emptyIdsOk && depSearcherOk) &&
  mustHold "p37_tapOrUntapAndSearchHandOrGraveyard.replay"
    (replayOk #[gTapPrompt, gTapDone, gUntapPrompt, gUntapDone,
      gSPrompt, gSHgChoice, gSHandShuffle, gSHandDone, gSGyShuffle, gSGyDone, gEmptyIds, gDepRes])

#guard
  -- 4. Pause-safe multi-card `Entering.returnExiledOnOpponentMonarch`:
  --    When card #1 (`shockBearA`) pauses on a CR 616.1 ETB replacement choice, card #2 (`bearB`)
  --    stays exiled and `g.pending` is not clobbered; once card #1's replacement resolves,
  --    both cards enter the battlefield and both fire `afterPermanentEnters` triggers.
  let shockBearA : CardDef := {
    bearA with
    staticAbilities := #[.replacement none (.entersTappedUnlessPay { items := #[.payLife (.const 2)] })]
  }
  let g0 := addPermanent g2Base etbLifeWatcher p1 p1
  let g0 := insertObject (insertObject g0 shockBearA p1 .exile) bearB p1 .exile
  let exA := (g0.objects.find? (·.name == shockBearA.name)).get!.id
  let exB := (g0.objects.find? (·.name == bearB.name)).get!.id
  let g1 := g0.createEffect (.gameRule (.returnOnOpponentMonarch exA p0) (.whileInZone exA .exile))
    (cause := some testCause)
  let g1 := g1.createEffect (.gameRule (.returnOnOpponentMonarch exB p0) (.whileInZone exB .exile))
    (cause := some testCause)
  let life0 := (g1.player p1).life
  let ctx : InterpCtx := { controller := p1, oneShotEffectId := ⟨973⟩ }
  let gPaused := ((g1.change (.pending .none)).runInstruction ctx
    (.player (.becomeMonarch .you))).runUntilIdleOrPrompt 0
  let declId? :=
    match gPaused.pending with
    | .chooseReplacement q cs =>
      if q == p1 then cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.entersTappedDeclinePayLife) else none
    | _ => none
  let pausedOk :=
    gPaused.sbaPaused &&
    declId?.isSome &&
    (gPaused.findObject? exB).any (·.zone == .exile) &&
    (gPaused.player p1).life == life0
  let gResumed := mustApplyRaw gPaused p1 (.chooseReplacement declId?.get!)
  let gSettled := settle gResumed 20
  let settledOk :=
    !gSettled.sbaPaused &&
    (gSettled.permanentsOf p1).any (fun o => o.name == shockBearA.name && o.status.tapped) &&
    (gSettled.permanentsOf p1).any (·.name == bearB.name) &&
    (gSettled.player p1).life == life0 + 4
  mustHold "p37_returnExiledOnOpponentMonarchPause" (pausedOk && settledOk) &&
  mustHold "p37_returnExiledOnOpponentMonarchPause.replay" (replayOk #[gPaused, gResumed, gSettled])

#guard
  -- 5. End-to-end multi-override `bindClose` + `.choose .cardName` `StepOutcome.chosenName?` retention:
  --    Choosing a card name then a color plus a life-gain event inside the same `.bind` step
  --    retains `chosenName?`, `chosenColor?`, and `lifeChanged` in `stepEnv` after `bindClose`.
  let v0 : VarId := ⟨0⟩
  let ctx : InterpCtx := { controller := p0, oneShotEffectId := ⟨974⟩ }
  let instr : Instruction :=
    .bind v0
      (.seq #[
        .player (.choose .you .cardName),
        .player (.choose .you .color),
        .life (.gain .you (.const 1))
      ])
      (.player (.choose .you .oddOrEven))
  let g1 := ((g2Base.change (.pending .none)).runInstruction ctx instr).runUntilIdleOrPrompt 0
  let g2 := mustApplyRaw g1 p0 (.chooseName "  P37 Bear A  ")
  let g3 := mustApplyRaw g2 p0 (.chooseMode 1)
  let boundOk :=
    match g3.currentStepEnv.find? (·.1 == v0) with
    | some (_, out) =>
      out.chosenName? == some "P37 Bear A" &&
      out.chosenColor? == some .blue &&
      out.lifeChanged == 1 &&
      out.succeeded
    | none => false
  let g4 := mustApplyRaw g3 p0 (.chooseMode 0)
  mustHold "p37_bindCloseChosenNameRetention" boundOk &&
  mustHold "p37_bindCloseChosenNameRetention.replay" (replayOk #[g1, g2, g3, g4])

#guard
  -- 6. `stepInterpChooseModes` and `stepInterpForEach` (`.chosenObjects`) empty & departed chooser skipping:
  let g0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let g0 := insertObject g0 elfA p1 .exile
  let p1ExileId := (g0.objects.find? (fun o => o.zone == .exile && o.owner == p1)).get!.id
  let gGone := (mustApplyRaw g0 p1 .concede).change (.pending .none)
  let p1Owner : PlayerExpr := .ownerOf (.target 0)
  let ctxLive : InterpCtx := { controller := p0, targets := #[Target.card p1ExileId, Target.player p2], oneShotEffectId := ⟨975⟩ }
  let ctxGone : InterpCtx := { controller := p1, oneShotEffectId := ⟨976⟩ }
  let modalSpec (chooser? : Option PlayerExpr) : ModalSpec := {
    modes := #[
      { body := .life (.gain .you (.const 3)) },
      { body := .life (.gain .you (.const 5)) }
    ]
    chooseAtResolution := true
    chooser?
  }
  let life0 := (gGone.player p0).life
  let gModeEmpty := (gGone.runInstruction ctxLive (.chooseModes (modalSpec (some noPlayer)))).runUntilIdleOrPrompt 0
  let gModeDep := (gGone.runInstruction ctxLive (.chooseModes (modalSpec (some p1Owner)))).runUntilIdleOrPrompt 0
  let gModeDepCtrl := (gGone.runInstruction ctxGone (.chooseModes (modalSpec none))).runUntilIdleOrPrompt 0
  let gModeLiveP2 := (gGone.runInstruction ctxLive (.chooseModes (modalSpec (some (.target 1))))).runUntilIdleOrPrompt 0
  let bfCreatures : ObjectExpr := .inZones .battlefield (.hasType .creature)
  let v0 : VarId := ⟨0⟩
  let forEachChosen (who : PlayerExpr) : Instruction :=
    .forEach (.chosenObjects who bfCreatures (.exact (.const 1))) v0 (.life (.gain .you (.const 3)))
  let gFeEmpty := (gGone.runInstruction ctxLive (forEachChosen noPlayer)).runUntilIdleOrPrompt 0
  let gFeDep := (gGone.runInstruction ctxLive (forEachChosen p1Owner)).runUntilIdleOrPrompt 0
  let gFeLiveP2 := (gGone.runInstruction ctxLive (forEachChosen (.target 1))).runUntilIdleOrPrompt 0
  let skippedOk :=
    #[gModeEmpty, gModeDep, gModeDepCtrl, gFeEmpty, gFeDep].all fun g =>
      g.pending == .none && (g.player p0).life == life0
  let livePromptsOk :=
    (match gModeLiveP2.pending with | .resolutionChoice q (.chooseOption (.mode ..)) => q == p2 | _ => false) &&
    (match gFeLiveP2.pending with | .resolutionChoice q (.chooseObjects _) => q == p2 | _ => false)
  mustHold "p37_chooseModesAndForEachChosenObjectsDeparted" (skippedOk && livePromptsOk) &&
  mustHold "p37_chooseModesAndForEachChosenObjectsDeparted.replay"
    (replayOk #[gGone, gModeEmpty, gModeDep, gModeDepCtrl, gModeLiveP2, gFeEmpty, gFeDep, gFeLiveP2])

#guard
  -- 7. `stepOnePerTypeKeep` departure safety & `deliverInterpDecline` `hasRemainingWork`:
  --    (a) When `chooser == ctx.controller` (`p0`) leaves on a single-frame `.onePerTypeKeep` stack,
  --        `deliverInterpDecline` keeps the frame alive so `victim` (`p1`) still sacrifices its
  --        unkept permanents without prompting departed `p0` for remaining types.
  --    (b) When `victim` (`p1`) leaves while `p0` is choosing, the prompt clears cleanly.
  --    (c) Direct `stepOnePerTypeKeep` skips permanents no longer controlled by `victim`.
  let g0 := addPermanent (addPermanent g3Base bearA p1 p1) bearB p1 p1
  let g0 := addPermanent (addPermanent g0 artA p1 p1) artB p1 p1
  let g0 := addPermanent g0 elfA p2 p2
  let ctx : InterpCtx := { controller := p0, targets := #[Target.player p1], oneShotEffectId := ⟨977⟩ }
  let tragicInstr : Instruction :=
    .moveZone (.inZones .battlefield (.controlledBy (.ofExpr (.target 0)))) .graveyard .sacrifice {
      choice? := some {
        chooser := .controller
        invertSelection := true
        onePerType := #[.creature, .artifact]
      }
    }
  let gPrompt := ((g0.change (.pending .none)).runInstruction ctx tragicInstr).runUntilIdleOrPrompt 0
  let promptOk :=
    match gPrompt.pending with
    | .resolutionChoice q (.chooseObjects _) => q == p0
    | _ => false
  -- (a) Chooser (`p0`) leaves:
  let gAfterP0 := mustApplyRaw gPrompt p0 .concede
  let chooserLeftOk :=
    (match gAfterP0.pending with
     | .resolutionChoice q _ => q != p0
     | _ => true) &&
    (gAfterP0.permanentsOf p1).isEmpty &&
    (gAfterP0.permanentsOf p2).any (·.name == elfA.name)
  -- (b) Victim (`p1`) leaves:
  let gAfterP1 := mustApplyRaw gPrompt p1 .concede
  let victimLeftOk :=
    match gAfterP1.pending with
    | .resolutionChoice _ _ => false
    | _ => true
  -- (c) Non-`victim` permanent in `allCands` is ignored by `stepOnePerTypeKeep`:
  let p2ElfId := (g0.permanentsOf p2).find? (·.name == elfA.name) |>.get!.id
  let (gCtrlGuard, csGuard) := stepOnePerTypeKeep g0 p0 p1 #[p2ElfId] #[.creature] #[] testCause
  let ctrlGuardOk :=
    csGuard.isEmpty && (gCtrlGuard.permanentsOf p2).any (·.id == p2ElfId)
  mustHold "p37_stepOnePerTypeKeepDeparture" (promptOk && chooserLeftOk && victimLeftOk && ctrlGuardOk) &&
  mustHold "p37_stepOnePerTypeKeepDeparture.replay" (replayOk #[gPrompt, gAfterP0, gAfterP1, gCtrlGuard])

#guard
  -- 8. `putLookedAndRest` `secondTake?` preserves non-controller `chooser` (`p1` instead of `ctx.controller = p0`):
  let g0 := pushOnTopOfLibrary g2Base p0 #[bearA, bearB, landA, landB]
  let ctx : InterpCtx := { controller := p0, oneShotEffectId := ⟨978⟩ }
  let inspectInstr : Instruction :=
    .player (.inspectLibrary {
      source := .topCards .you (.const 4) false
      chooser := .matching .opponent .any
      action := .takeMatching (.hasType .creature) (.exact (.const 1)) (.hand .owner) {} false false
        (some (.hasType .land, .exact (.const 1), .hand .owner, {}))
      rest := .bottomRandom
    })
  let g1 := ((g0.change (.pending .none)).runInstruction ctx inspectInstr).runUntilIdleOrPrompt 0
  let p1BearPick :=
    match g1.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      if q == p1 then spec.candidates[0]? else none
    | _ => none
  let firstOk := p1BearPick.isSome
  let g2 := mustApplyRaw g1 p1 (.choosePermanents #[p1BearPick.get!])
  let p1LandPick :=
    match g2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      if q == p1 then spec.candidates[0]? else none
    | _ => none
  let secondOk := p1LandPick.isSome
  let g3 := mustApplyRaw g2 p1 (.choosePermanents #[p1LandPick.get!])
  let finalOk := (g3.player p0).hand.size == 2
  mustHold "p37_putLookedAndRestSecondTakeChooser" (firstOk && secondOk && finalOk) &&
  mustHold "p37_putLookedAndRestSecondTakeChooser.replay" (replayOk #[g1, g2, g3])

#guard
  -- 9. `TriggerMatch/Tasks.lean` `deliverInterpDecline` `.payManaXStep` `onNo` delivery,
  --    and `Interpreter/Stack.lean` `execStackWithConts` `chooseOne = true` preserving `nonlegendary` / `enterMods?`:
  -- (a) Single-frame `.payManaXStep` with `onNo != .noop` survives `deliverInterpDecline (some p0)`
  --     and runs `onNo` for living `p1`.
  let ctxX : InterpCtx := { controller := p0, targets := #[Target.player p1], oneShotEffectId := ⟨979⟩ }
  let stX : InterpState := {
    ctx := ctxX
    stack := #[.payManaXStep p0 { symbols := #[.x] } .noop (.life (.gain (.target 0) (.const 5))) testCause none]
  }
  let life1 := (g2Base.player p1).life
  let gX0 := (g2Base.change (.pending .none)).change (.pushTask (.interp stX))
  let gX1 := gX0.deliverInterpDecline (some p0)
  let gX2 := gX1.runUntilIdleOrPrompt 0
  let payManaXOk := (gX2.player p1).life == life1 + 5
  -- (b) `execStackWithConts` `.copyStackObject` (`chooseOne := true`, `nonlegendary := true`,
  --     `enterMods? := some { grantKeywordsIndefinite := #[.simple .haste] }`) prompts for which
  --     of 2 stack spells to copy instead of falling through to `execStackNoPause`, and preserves
  --     `nonlegendary` + `haste`.
  let (gS1, sid1) := putSpellOnStack g2Base p0 legCreatureA
  let (gS2, sid2) := putSpellOnStack gS1 p0 legCreatureB
  let ctxCopy : InterpCtx := { controller := p0, oneShotEffectId := ⟨980⟩ }
  let copyInstr : Instruction :=
    .stack (.copyStackObject (.inZones .stack (.hasType .creature)) (.const 1) false none
      true true (some { grantKeywordsIndefinite := #[.simple .haste] }))
  let gCopyPrompt := ((gS2.change (.pending .none)).runInstruction ctxCopy copyInstr).runUntilIdleOrPrompt 0
  let copyPromptOk :=
    match gCopyPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.candidates.contains sid1 && spec.candidates.contains sid2
    | _ => false
  let gCopied := mustApplyRaw gCopyPrompt p0 (.choosePermanents #[sid2])
  let copiedObj? := gCopied.objects.find? fun o => o.zone == .stack && o.isCopy && o.name == legCreatureB.name
  let copyPropsOk :=
    match copiedObj? with
    | some c =>
      !c.printed.supertypes.contains .legendary &&
      c.spellCopyEnterMods?.any (fun em => em.grantKeywordsIndefinite.contains (.simple .haste))
    | none => false
  let gResolved := settle gCopied 30
  let resolvedCopyOk :=
    (gResolved.permanentsOf p0).any fun o =>
      o.name == legCreatureB.name && o.printed.isToken && !gResolved.isLegendary o && gResolved.hasSimpleKeyword o .haste
  mustHold "p37_payManaXStepDeclineAndCopyStackChooseOne"
    (payManaXOk && copyPromptOk && copyPropsOk && resolvedCopyOk) &&
  mustHold "p37_payManaXStepDeclineAndCopyStackChooseOne.replay"
    (replayOk #[gX0, gX1, gX2, gCopyPrompt, gCopied, gResolved])

end Part37A

end Phase37RegressionsA

end Mtg.Engine.EventTests
