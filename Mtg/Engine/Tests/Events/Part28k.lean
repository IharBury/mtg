import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 31 Regressions (Defect #38): APNAP multi-player `.scry`/`.surveil`/`.proliferate`/
`.discover`/`.shuffle` & guarded `fusedScryDraw?`, pause-safe `finishInspectLibraryRest`
`.shuffleIntoLibrary`, `.whileInZone` installation validation in `effectDurationStillValid`,
and CR 616.1 / `tempCopyUntilEot` / `sbaPaused` / APNAP `shuffleThen`-safe MBA conjure -/
section Phase31Regressions

namespace Part31G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2

private def g2Base : Game :=
  emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P31 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P31 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P31 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def elfB : CardDef := creature "P31 Elf B" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def bigOgre : CardDef := creature "P31 Ogre" (ManaCost.ofGeneric 6) #[.ogre] 6 6
private def landA : CardDef := { name := "P31 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P31 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part31 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def shuffledPlayersSince (g : Game) (startIdx : Nat) : Array PlayerId :=
  Id.run do
    let mut out : Array PlayerId := #[]
    for i in [startIdx:g.events.size] do
      match g.events[i]! with
      | .rules _ (.player (.shuffled p _)) _ _ => out := out.push p
      | _ => pure ()
    return out

#guard
  -- 1. Multi-player `.scry` + `.drawCards` (`fusedScryDraw?` guard) & departed-first-entry
  --    unfiltered `.ownerOf` in `fusedScryDraw?` + APNAP order on non-seat-0 active player.
  let g0 := withTurnOf g3Base p1 -- APNAP order: p1, p2, p0
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[bearA, elfA]
  let scryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.matching .anyPlayer .any) (.const 1)),
      .player (.drawCards (.matching .anyPlayer .any) (.const 1))
    ]
  }
  let gP1 := g0.applyEffect p0 scryDrawEff #[]
  let p1PendingOk := match gP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let p1Top := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.scry #[] #[p1Top])
  let p2PendingOk := match gP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let p2Top := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.scry #[p2Top] #[])
  let p0PendingOk := match gP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let p0Top := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.scry #[p0Top] #[])
  -- Also check unfiltered `.ownerOf` with departed first object + living second object:
  -- `fusedScryDraw?` must filter `g.stillInGame` so it fuses on the living owner (`p1`) rather than
  -- selecting departed `p2` and dropping `p1`.
  let gDep0 := pushOnTopOfLibrary g3Base p1 #[elfA, elfB]
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearA p2 .exile) bearB p1 .exile
  let depScryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.ownerOf (.inZones .exile .anyObject)) (.const 1)),
      .player (.drawCards (.ownerOf (.inZones .exile .anyObject)) (.const 1))
    ]
  }
  let gDepScry := gDep2.applyEffect p0 depScryDrawEff #[]
  let depPendingOk := match gDepScry.pending with | .scry q 1 _ => q == p1 | _ => false
  let depTop := (gDepScry.player p1).library.back!
  let gDepDone := mustApply gDepScry p1 (.scry #[depTop] #[])
  let ok :=
    p1PendingOk && p2PendingOk && p0PendingOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.size == 1 &&
    (gDone.player p2).hand.size == 1 &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.followMovedToZone? p1Top (· == .hand p1)).isNone &&
    (gDone.followMovedToZone? p2Top (· == .hand p2)).isSome &&
    (gDone.followMovedToZone? p0Top (· == .hand p0)).isSome &&
    depPendingOk &&
    gDepDone.pending == .none &&
    (gDepDone.player p1).hand.size == 1 &&
    (gDepDone.followMovedToZone? depTop (· == .hand p1)).isSome
  mustHold "p31_multiPlayerScryDraw" ok &&
  mustHold "p31_multiPlayerScryDraw.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepScry, gDepDone])

#guard
  -- 2. Multi-player APNAP `.surveil` (non-seat-0 active player `p1` → APNAP order `p1, p2, p0`).
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA]) p1 #[bearB]) p2 #[elfA]
  let surveilEff : Effect := {
    body := .player (.surveil (.matching .anyPlayer .any) (.const 1))
  }
  let gP1 := g0.applyEffect p0 surveilEff #[]
  let p1Ok := match gP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let c1 := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.surveil #[] #[c1])
  let p2Ok := match gP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let c2 := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.surveil #[c2] #[])
  let p0Ok := match gP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let c0 := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.surveil #[] #[c0])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.player p1).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearB.name)) &&
    (gDone.player p2).graveyard.isEmpty &&
    (gDone.player p2).library.back? == some c2 &&
    (gDone.player p0).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerSurveilApnap" ok &&
  mustHold "p31_multiPlayerSurveilApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 3. Multi-player APNAP `.proliferate` (`tgtOnly? = none`) AND departed-player skipping
  --    (never opening `Pending.chooseProliferate` for a departed player).
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := addPermanent g0 bearA p0 p0
  let bearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let g0 := g0.putCountersCore bearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifAll : Effect := {
    body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none)
  }
  let gP1 := g0.applyEffect p0 prolifAll #[]
  let p1Ok := match gP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.targets #[.permanent bearId])
  let p2Ok := match gP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.targets #[.permanent bearId])
  let p0Ok := match gP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.targets #[.permanent bearId])
  -- Departed player via unfiltered `.ownerOf`: put a card owned by departed `p2` BEFORE a card
  -- owned by living `p1` in exile so `[0]?` would have hit departed `p2`.
  let gDep0 := addPermanent g3Base bearA p0 p0
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearB p2 .exile) elfA p1 .exile
  let depBearId := (gDep2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep2 := gDep2.putCountersCore depBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifExileOwners : Effect := {
    body := .player (.proliferate (.ownerOf (.inZones .exile .anyObject)) (.const 1) none)
  }
  let gDepOnly := (insertObject gDep1 bearB p2 .exile).applyEffect p0 prolifExileOwners #[]
  let depOnlyNoPrompt := gDepOnly.pending == .none
  let gDepPrompt := gDep2.applyEffect p0 prolifExileOwners #[]
  let depOnlyP1Ok := match gDepPrompt.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gDepDone := mustApply gDepPrompt p1 (.targets #[.permanent depBearId])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.object! bearId).status.counterCount .plusOnePlusOne == 4 &&
    depOnlyNoPrompt &&
    depOnlyP1Ok &&
    gDepDone.pending == .none &&
    (gDepDone.object! depBearId).status.counterCount .plusOnePlusOne == 2
  mustHold "p31_multiPlayerAndDepartedProliferate" ok &&
  mustHold "p31_multiPlayerAndDepartedProliferate.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepOnly, gDepPrompt, gDepDone])

#guard
  -- 4. Multi-player APNAP `.discover` with missed-bottom random ordering and hand fallback.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- Top of library is the LAST inserted card:
  -- p1 library (bottom -> top): [elfA (MV1, hit), landA (miss), bigOgre (miss)]
  -- p2 library (bottom -> top): [elfB (MV1, hit), landB (miss)]
  -- p0 library (bottom -> top): [bearA (MV2, hit)]
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[elfB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA]
  let discEff : Effect := {
    body := .player (.discover (.matching .anyPlayer .any) (.const 2))
  }
  let gP1Cast := g0.applyEffect p0 discEff #[]
  let p1CastOk := match gP1Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p1 | _ => false
  -- p1 declines free cast -> elfA goes to p1's hand, then p1 has 2 missed cards needing random order!
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let (p1RandOk, p1Missed) :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library q) _) => (q == p1 && ids.size == 2, ids)
    | _ => (false, #[])
  -- Supply p1's missed-card bottom order -> now p2's discover prompt opens!
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let p2CastOk := match gP2Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p2 | _ => false
  -- p2 declines free cast -> elfB goes to p2's hand, 1 missed card auto-bottomed -> p0's discover prompt opens!
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let p0CastOk := match gP0Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p0 | _ => false
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    p1CastOk && p1RandOk && p2CastOk && p0CastOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.any (fun id => (gDone.findObject? id).any (·.name == elfA.name)) &&
    (gDone.player p1).library.size == 2 &&
    (gDone.player p2).hand.any (fun id => (gDone.findObject? id).any (·.name == elfB.name)) &&
    (gDone.player p2).library.size == 1 &&
    (gDone.player p0).hand.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerDiscoverApnap" ok &&
  mustHold "p31_multiPlayerDiscoverApnap.replay" (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

#guard
  -- 5. Multi-player APNAP `.shuffle` when non-seat-0 player `p1` is active:
  --    prompts in APNAP order `[p1, p2, p0]` and emits `GameEvent.shuffled` for every living player.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let shufEff : Effect := {
    body := .player (.shuffle (.matching .anyPlayer .any))
  }
  let gS1 := g0.applyEffect p0 shufEff #[]
  let s1Ok := match gS1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gS2 := mustApply gS1 p1 (.supplyOrder (gS1.player p1).library)
  let s2Ok := match gS2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gS3 := mustApply gS2 p2 (.supplyOrder (gS2.player p2).library)
  let s3Ok := match gS3.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gS3 p0 (.supplyOrder (gS3.player p0).library)
  let shuffledOrder := shuffledPlayersSince gDone startIdx
  let ok :=
    s1Ok && s2Ok && s3Ok &&
    gDone.pending == .none &&
    shuffledOrder == #[p1, p2, p0]
  mustHold "p31_multiPlayerShuffleApnap" ok &&
  mustHold "p31_multiPlayerShuffleApnap.replay" (replayOk #[gS1, gS2, gS3, gDone])

#guard
  -- 6. `finishInspectLibraryRest` `.shuffleIntoLibrary` under CR 616.1 replacement pause:
  --    moving card 1 pauses on `Pending.chooseReplacement` BEFORE card 2 moves to library or
  --    shuffle runs; after resolving the choice, card 2 moves into library and shuffle completes.
  let g0 := pushOnTopOfLibrary g2Base p0 #[landA, landB]
  let g0 := insertObject (insertObject g0 bearA p0 .stack (some p0)) bearB p0 .exile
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
  let startIdx := g1.events.size
  let gPaused := g1.finishInspectLibraryRest p0 .shuffleIntoLibrary #[id1, id2] testCause
  -- While paused on card 1's CR 616.1 replacement choice, card 2 is STILL in exile and no shuffle occurred!
  let pausedOk :=
    (match gPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridA && cs.contains ridB
     | _ => false) &&
    (gPaused.findObject? id2).any (·.zone == .exile) &&
    (shuffledPlayersSince gPaused startIdx).isEmpty
  let gAfterRepl := mustApplyRaw gPaused p0 (.chooseReplacement ridA)
  -- Card 1 was exiled by replacement, card 2 moved into p0's library, and now shuffleLibrary prompt is open!
  let shufOpenOk :=
    (match gAfterRepl.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gAfterRepl.followMovedToZone? id1 (· == .exile)).isSome &&
    (gAfterRepl.followMovedToZone? id2 (· == .library p0)).isSome
  let gDone := mustApplyRaw gAfterRepl p0 (.supplyOrder (gAfterRepl.player p0).library)
  let ok :=
    pausedOk && shufOpenOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p0]
  mustHold "p31_finishInspectLibraryRestShufflePause" ok &&
  mustHold "p31_finishInspectLibraryRestShufflePause.replay" (replayOk #[gPaused, gAfterRepl, gDone])

#guard
  -- 7. `.whileInZone oid z` installation validation in `effectDurationStillValid`:
  --    installing a `.whileInZone` continuous effect OR rule effect after `oid` is not in `z`
  --    installs neither effect and emits no resolution log; when `oid` IS in `z`, both install.
  let g0 := addPermanent (insertObject g2Base elfA p0 (.graveyard p0)) bearA p0 p0
  let srcGyId := (g0.objects.find? (·.name == elfA.name)).get!.id
  let tgtBearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let contEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let ruleEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyRule (.whileInZone .this .exile) (.player (.lifeTotalCantChange .you)))
  }
  -- (a) Source is in graveyard (NOT in exile): neither installs, zero new active effects or logs.
  let effCount0 := g0.activeEffects.size
  let logCount0 := g0.log.size
  let gSkip1 := g0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcGyId)
  let gSkip2 := gSkip1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcGyId)
  let skippedOk :=
    gSkip2.activeEffects.size == effCount0 &&
    gSkip2.log.size == logCount0 &&
    gSkip2.snapshotPT (gSkip2.object! tgtBearId) == (2, 2)
  -- (b) Source IS in exile: both install and take effect immediately.
  let (gEx0, srcExId) := g0.move srcGyId .exile none (cause := some testCause)
  let gInst1 := gEx0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcExId)
  let gInst2 := gInst1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcExId)
  let installedOk :=
    gInst2.activeEffects.size == gEx0.activeEffects.size + 2 &&
    gInst2.snapshotPT (gInst2.object! tgtBearId) == (4, 4) &&
    gInst2.activeEffects.any (fun (_, e) =>
      match e with
      | .playerRule _ .lifeCantChange (.whileInZone oid .exile) => oid == srcExId
      | _ => false)
  mustHold "p31_whileInZoneInstallValidation" (skippedOk && installedOk) &&
  mustHold "p31_whileInZoneInstallValidation.replay" (replayOk #[gSkip2, gInst2])

#guard
  -- 8. Conjured battlefield permanents under:
  --    (a) non-commuting CR 616.1 ETB replacement choices (`+1` vs `×2` counters) across 2 conjured cards,
  --        pausing card 2 cleanly while card 1's `Pending.chooseReplacement` is open;
  --    (b) `tempCopyUntilEot` (enters as a copy of a creature with haste until EOT with `isToken == false`,
  --        and reverts to the conjured printed card at EOT).
  let counterBearA : CardDef := {
    bearA with
    name := "P31 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P31 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9001⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9002⟩, counterKind := some .plusOnePlusOne }
  let gC0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let (gCPause1, _) := gC0.conjureCards p0 #[counterBearA, counterBearB] .battlefield (cause := some testCause)
  -- Paused on card 1 BEFORE either card entered the battlefield:
  let cPause1Ok :=
    (match gCPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearA.name) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `+1` first on card 1 -> (1 + 1) * 2 = 4 counters, then card 2 pauses on its own choice!
  let gCPause2 := mustApply gCPause1 p0 (.chooseReplacement ridAdd)
  let cPause2Ok :=
    (match gCPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gCPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gCPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `×2` first on card 2 -> (1 * 2) + 1 = 3 counters!
  let gCDone := mustApply gCPause2 p0 (.chooseReplacement ridMult)
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 3)
  -- (b) `tempCopyUntilEot`: conjure a Cursed-Mirror-like artifact onto battlefield while `bigOgre` is present.
  let mirrorCard : CardDef := {
    name := "P31 Conjured Mirror"
    manaCost := ManaCost.ofGeneric 3
    types := #[.artifact]
    staticAbilities := #[
      .replacement none (.asEntersMayCopy { zones := .battlefield, pred := .hasType .creature }
        .untilEndOfTurn #[.addKeywords #[Keyword.haste]])
    ]
  }
  let gM0 := addPermanent g2Base bigOgre p0 p0
  let ogreId := (gM0.permanentsOf p0).find? (·.name == bigOgre.name) |>.get!.id
  let (gMPause, _) := gM0.conjureCards p0 #[mirrorCard] .battlefield (cause := some testCause)
  let copyChoice? : Option ReplacementId :=
    match gMPause.pending with
    | .chooseReplacement q cs =>
      if q == p0 then
        cs.find? (fun (rid : ReplacementId) =>
          match rid.kind with
          | .entersAsCopyCreatureUntilEot cid => cid == ogreId
          | _ => false)
      else none
    | _ => none
  let (mCopyOk, gMCopy, gMEot) :=
    match copyChoice? with
    | some rid =>
      let gCopied := mustApply gMPause p0 (.chooseReplacement rid)
      let conjured? := (gCopied.permanentsOf p0).find? (fun o => o.id != ogreId && o.printed.name == mirrorCard.name)
      let copiedOk :=
        match conjured? with
        | some obj =>
          gCopied.pending == .none &&
          !obj.printed.isToken &&
          gCopied.name obj == bigOgre.name &&
          gCopied.hasKeyword obj (· == Keyword.haste) &&
          gCopied.snapshotPT obj == (6, 6)
        | none => false
      let gCleared := gCopied.clearEOT
      let revertedOk :=
        match conjured?.bind (fun o => gCleared.findObject? o.id) with
        | some obj =>
          !obj.printed.isToken &&
          gCleared.name obj == mirrorCard.name &&
          !gCleared.hasKeyword obj (· == Keyword.haste) &&
          !gCleared.isCreature obj
        | none => false
      (copiedOk && revertedOk, gCopied, gCleared)
    | none => (false, gMPause, gMPause)
  mustHold "p31_conjureCr616AndTempCopy" (cPause1Ok && cPause2Ok && cDoneOk && mCopyOk) &&
  mustHold "p31_conjureCr616AndTempCopy.replay" (replayOk #[gCPause1, gCPause2, gCDone, gMPause, gMCopy, gMEot])

#guard
  -- 9. Multi-player `.conjure` with `shuffleAfter := true`:
  --    executes in APNAP order `[p1, p2, p0]` on `p1`'s turn, conjures into every living
  --    player's library, and emits `GameEvent.shuffled` for every living player without clobbering.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[landA, landB]) p1 #[landA, landB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let conjureShufEff : Effect := {
    body := .create (.conjure (.matching .anyPlayer .any) (.const 1) (.namedCard .moxRuby)
      (.library .owner .top) {} true)
  }
  let gP1 := g0.applyEffect p0 conjureShufEff #[]
  let p1ShufOk := match gP1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.supplyOrder (gP1.player p1).library)
  let p2ShufOk := match gP2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.supplyOrder (gP2.player p2).library)
  let p0ShufOk := match gP0.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.supplyOrder (gP0.player p0).library)
  let hasMoxRuby (g : Game) (p : PlayerId) : Bool :=
    (g.player p).library.any fun id =>
      (g.findObject? id).any (fun o => o.name == "Mox Ruby" && !o.printed.isToken && o.owner == p)
  let ok :=
    p1ShufOk && p2ShufOk && p0ShufOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p1, p2, p0] &&
    hasMoxRuby gDone p1 && hasMoxRuby gDone p2 && hasMoxRuby gDone p0
  mustHold "p31_multiPlayerConjureShuffleApnap" ok &&
  mustHold "p31_multiPlayerConjureShuffleApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 10. Effect controller (`p1`) conceding during their own multi-player `.scry`, `.surveil`,
  --     and `.proliferate` as the last instruction (`isQueueEmpty == true`, `stack.size == 1`):
  --     `deliverInterpDecline` must preserve the loop frame so remaining living players (`p2`, `p0`)
  --     still take the action.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0; p1 is ALSO effect controller!
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  -- (a) Scry: p1 controls and concedes while prompted -> p2 and p0 still scry.
  let scryEff : Effect := { body := .player (.scry (.matching .anyPlayer .any) (.const 1)) }
  let gScryP1 := g0.applyEffect p1 scryEff #[]
  let scryP1Ok := match gScryP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let gScryP2 := mustApply gScryP1 p1 .concede
  let scryP2Ok := match gScryP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let scryTop2 := (gScryP2.player p2).library.back!
  let gScryP0 := mustApply gScryP2 p2 (.scry #[] #[scryTop2])
  let scryP0Ok := match gScryP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let scryTop0 := (gScryP0.player p0).library.back!
  let gScryDone := mustApply gScryP0 p0 (.scry #[] #[scryTop0])
  let scryOk :=
    scryP1Ok && scryP2Ok && scryP0Ok &&
    gScryDone.pending == .none &&
    (gScryDone.player p2).library[0]? == some scryTop2 &&
    (gScryDone.player p0).library[0]? == some scryTop0
  -- (b) Surveil: p1 controls and concedes while prompted -> p2 and p0 still surveil.
  let surveilEff : Effect := { body := .player (.surveil (.matching .anyPlayer .any) (.const 1)) }
  let gSurvP1 := g0.applyEffect p1 surveilEff #[]
  let survP1Ok := match gSurvP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let gSurvP2 := mustApply gSurvP1 p1 .concede
  let survP2Ok := match gSurvP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let survTop2 := (gSurvP2.player p2).library.back!
  let gSurvP0 := mustApply gSurvP2 p2 (.surveil #[] #[survTop2])
  let survP0Ok := match gSurvP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let survTop0 := (gSurvP0.player p0).library.back!
  let gSurvDone := mustApply gSurvP0 p0 (.surveil #[] #[survTop0])
  let survOk :=
    survP1Ok && survP2Ok && survP0Ok &&
    gSurvDone.pending == .none &&
    (gSurvDone.player p2).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == landB.name)) &&
    (gSurvDone.player p0).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == elfA.name))
  -- (c) Proliferate: p1 controls and concedes while prompted -> p2 and p0 still proliferate.
  let gPr0 := addPermanent g0 bearA p0 p0
  let prBearId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gPr0 := gPr0.putCountersCore prBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifEff : Effect := { body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none) }
  let gPrP1 := gPr0.applyEffect p1 prolifEff #[]
  let prP1Ok := match gPrP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gPrP2 := mustApply gPrP1 p1 .concede
  let prP2Ok := match gPrP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gPrP0 := mustApply gPrP2 p2 (.targets #[.permanent prBearId])
  let prP0Ok := match gPrP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gPrDone := mustApply gPrP0 p0 (.targets #[.permanent prBearId])
  let prolifOk :=
    prP1Ok && prP2Ok && prP0Ok &&
    gPrDone.pending == .none &&
    (gPrDone.object! prBearId).status.counterCount .plusOnePlusOne == 3
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops" (scryOk && survOk && prolifOk) &&
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops.replay"
    (replayOk #[gScryP1, gScryP2, gScryP0, gScryDone, gSurvP1, gSurvP2, gSurvP0, gSurvDone, gPrP1, gPrP2, gPrP0, gPrDone])

#guard
  -- 11. Multi-player `.discover` inside `.bind` unions per-player discovered hit IDs
  --     (excluding missed exiles) across all players instead of keeping only the last player's hit.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- p1 discovers elfA (MV 1) after 2 misses (bigOgre MV 6, landA MV 0);
  -- p2 discovers bearB (MV 2) after 1 miss (landB MV 0);
  -- p0 discovers elfB (MV 1) with 0 misses.
  -- Bound step objects must be all 3 hits (count = 3, sum MV = 1 + 2 + 1 = 4, excluding bigOgre MV 6).
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[bearB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[elfB]
  let p0Life0 := (g0.player p0).life
  let p2Life0 := (g0.player p2).life
  let boundDiscEff : Effect := {
    body := .bind ⟨0⟩ (.player (.discover (.matching .anyPlayer .any) (.const 2)))
      (.seq #[
        .life (.gain .you (.count (.stepObjects ⟨0⟩))),
        .life (.gain (.ownerOf (.inZones { zones := #[.hand], owner := .any } (.named (.literal bearB.name))))
          (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))
      ])
  }
  let gP1Cast := g0.applyEffect p0 boundDiscEff #[]
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let p1Missed :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library _) _) => ids
    | _ => #[]
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    gDone.pending == .none &&
    (gDone.player p0).life == p0Life0 + 3 &&
    (gDone.player p2).life == p2Life0 + 4
  mustHold "p31_multiPlayerDiscoverBindUnionHits" ok &&
  mustHold "p31_multiPlayerDiscoverBindUnionHits.replay"
    (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

end Part31G1

end Phase31Regressions

end Mtg.Engine.EventTests
