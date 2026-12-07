import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 33 Regressions (Defect #40): departed-chooser / empty-`evalPlayer`
fallback skipping across `MoveZone`/`Permanent`/`Player`/`Stack`/`MoveZoneHelpers`,
multi-Aura `.attachToPlayer` `candidatePool` preservation across `remainingAuras`
(`ResolutionChoices/Option` & `Leaving/Redirect`), multi-spell `.copyStackObject` /
`.chooseNewTargets` combined `.retargetStackObjects`, and PR #820 omitted-default-arg
`.rollDie` / `.afterConniveLoop` leave & decline handling -/
section Phase33Regressions

namespace Part33G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def p3 : PlayerId := ⟨3⟩

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P33 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P33 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P33 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P33 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1

private def g4Base : Game :=
  let lib := #[bearA, bearB, bearC]
  let g := (miniStart #[
    ("Alice", none, lib, #[]),
    ("Bob", none, lib, #[]),
    ("Charlie", none, lib, #[]),
    ("Dana", none, lib, #[])
  ]).advanceStep
  ((emptyHand g p0).beginStep .precombatMain).change (.priority p0)

private def boltDef (name : String) : CardDef := {
  name
  manaCost := ManaCost.ofColors [.red]
  types := #[.instant]
  spellAbility := some {
    effect := {
      targets := .anyTarget
      body := .damage (.deal .this (.targetSlot 0) (.const 3))
    }
  }
}

private def curseAuraDef (name : String) : CardDef := {
  name
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  subtypes := #[.aura, .curse]
  staticAbilities := #[.enchantRestriction { domain := .player .any }]
}

private def noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part33 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part33 supplyIndex {i} failed: {e}"

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def putTargetedSpellOnStack (g : Game) (caster : PlayerId) (card : CardDef)
    (tgt : Target) : Game × ObjectId :=
  let g1 := insertObject g card caster (.hand caster)
  let cid := (g1.player caster).hand.back!
  let (g2, sid) := g1.move cid .stack (some caster) (verb := some .cast) (actor := some caster)
    (cause := some testCause)
  let g3 := g2.change (.pushStack {
    objectId := sid, controller := caster, targets := #[tgt], targetsAnnounced := true })
  (g3, sid)

#guard
  -- 1. `Interpreter/MoveZone.lean` (`execMoveZone` `mods.choice?`):
  --    (a) Departed `.controller` skips without opening `Pending.resolutionChoice p1 ...`.
  --    (b) Explicit `.player` resolving to a departed player (`.ownerOf (.target 0)` where
  --        the target card is owned by departed `p1` in exile/battlefield) or to empty (`noPlayer`)
  --        skips cleanly without prompting `p1` or falling back to living `p0`.
  let g0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let g0 := insertObject (insertObject g0 bearA p0 (.hand p0)) bearB p0 (.hand p0)
  let g0 := insertObject g0 elfA p1 (.exile)
  let p1ExileId := (g0.objects.find? (fun o => o.zone == .exile && o.owner == p1)).get!.id
  let gGone := mustApplyRaw g0 p1 .concede
  let ctxGone : InterpCtx := { controller := p1, oneShotEffectId := ⟨901⟩ }
  let ctxLive : InterpCtx := { controller := p0, targets := #[Target.card p1ExileId], oneShotEffectId := ⟨902⟩ }
  let bfCreatures : ObjectExpr := .inZones .battlefield (.hasType .creature)
  let gDepCtrl := (gGone.runInstruction ctxGone
    (.moveZone bfCreatures .exile .exile { choice? := some { chooser := .controller, count := .exact (.const 1) } })).runUntilIdleOrPrompt 0
  let gDepPlayer := (gGone.runInstruction ctxLive
    (.moveZone bfCreatures .exile .exile { choice? := some { chooser := .player (.ownerOf (.target 0)), count := .exact (.const 1) } })).runUntilIdleOrPrompt 0
  let gEmptyPlayer := (gGone.runInstruction ctxLive
    (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard
      { choice? := some { chooser := .player noPlayer, count := .exact (.const 1) } })).runUntilIdleOrPrompt 0
  let ok :=
    gDepCtrl.pending == .none &&
    gDepPlayer.pending == .none &&
    gEmptyPlayer.pending == .none &&
    (gEmptyPlayer.player p0).hand.size == (gGone.player p0).hand.size
  mustHold "p33_moveZoneDepartedChooser" ok &&
  mustHold "p33_moveZoneDepartedChooser.replay" (replayOk #[gGone, gDepCtrl, gDepPlayer, gEmptyPlayer])

#guard
  -- 2. `Interpreter/Permanent.lean` (`setTapped`, `modifyCounters` all 3 choice paths,
  --    `attachToPlayer`, `assimilate`): departed chooser and empty `.player` skip cleanly
  --    without prompting departed `p1` or falling back to living `p0`.
  let g0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let c1 := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let c2 := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g0 := g0.recordPutCounters c1 .plusOnePlusOne 1 (cause := some testCause)
  let g0 := g0.recordPutCounters c2 .plusOnePlusOne 1 (cause := some testCause)
  let g0 := addPermanent g0 (curseAuraDef "P33 Dep Curse") p0 p0
  let depCurseId := (g0.permanentsOf p0).find? (·.name == "P33 Dep Curse") |>.get!.id
  let g0 := g0.attachAuraToPlayer (g0.object! depCurseId) p0 (cause := some testCause)
  let g0 := insertObject g0 elfA p1 .exile
  let p1ExileId := (g0.objects.find? (fun o => o.zone == .exile && o.owner == p1)).get!.id
  let gGone := mustApplyRaw g0 p1 .concede
  let ctxLive : InterpCtx := { controller := p0, targets := #[Target.card p1ExileId], oneShotEffectId := ⟨903⟩ }
  let p1Owner : PlayerExpr := .ownerOf (.target 0)
  let bfCreatures : ObjectExpr := .inZones .battlefield (.hasType .creature)
  let bfAuras : ObjectExpr := .inZones .battlefield (.hasSubtype (.literal .aura))
  let gTapDep := (gGone.runInstruction ctxLive
    (.permanent (.setTapped bfCreatures true (some { chooser := .player p1Owner, count := .exact (.const 1) })))).runUntilIdleOrPrompt 0
  let gTapEmpty := (gGone.runInstruction ctxLive
    (.permanent (.setTapped bfCreatures true (some { chooser := .player noPlayer, count := .exact (.const 1) })))).runUntilIdleOrPrompt 0
  let gCtrHyde := (gGone.runInstruction ctxLive
    (.permanent (.modifyCounters (.remove none (.exact (.const 1))) bfCreatures
      (some { chooser := .player p1Owner, count := .exact (.const 1) })))).runUntilIdleOrPrompt 0
  let gCtrPut := (gGone.runInstruction ctxLive
    (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) bfCreatures
      (some { chooser := .player noPlayer, count := .exact (.const 1) })))).runUntilIdleOrPrompt 0
  let gCtrGen := (gGone.runInstruction ctxLive
    (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) bfCreatures
      (some { chooser := .player p1Owner, count := .exact (.const 1), extremeMetric? := some (true, .stat .power) })))).runUntilIdleOrPrompt 0
  let gAuraDep := (gGone.runInstruction ctxLive
    (.permanent (.attachToPlayer bfAuras (.chosenBy p1Owner (.exact 1) { relation := .anyPlayer, pred := .any }) false))).runUntilIdleOrPrompt 0
  let gAuraEmpty := (gGone.runInstruction ctxLive
    (.permanent (.attachToPlayer bfAuras (.chosenBy noPlayer (.exact 1) { relation := .anyPlayer, pred := .any }) false))).runUntilIdleOrPrompt 0
  -- Single legal player (`p2`, the only living opponent of `p0` after `p1` leaves) still auto-attaches even when chooser is departed/empty:
  let gAuraDepSingle := (gGone.runInstruction ctxLive
    (.permanent (.attachToPlayer bfAuras (.chosenBy p1Owner (.exact 1) { relation := .opponent, pred := .any }) false))).runUntilIdleOrPrompt 0
  let gAssimDep := (gGone.runInstruction ctxLive
    (.permanent (.assimilate bfCreatures (some { chooser := .player p1Owner, count := .exact (.const 1) }) false))).runUntilIdleOrPrompt 0
  let gAssimEmpty := (gGone.runInstruction ctxLive
    (.permanent (.assimilate bfCreatures (some { chooser := .player noPlayer, count := .exact (.const 1) }) false))).runUntilIdleOrPrompt 0
  let allQuiet := #[gTapDep, gTapEmpty, gCtrHyde, gCtrPut, gCtrGen, gAuraDep, gAuraEmpty, gAuraDepSingle, gAssimDep, gAssimEmpty].all
    (fun g => g.pending == .none)
  let singleAutoAttachOk :=
    (gAuraDep.object! depCurseId).attachedToPlayer == some p0 &&
    (gAuraEmpty.object! depCurseId).attachedToPlayer == some p0 &&
    (gAuraDepSingle.object! depCurseId).attachedToPlayer == some p2
  mustHold "p33_permanentDepartedChooser" (allQuiet && singleAutoAttachOk) &&
  mustHold "p33_permanentDepartedChooser.replay"
    (replayOk #[gGone, gTapDep, gTapEmpty, gCtrHyde, gCtrPut, gCtrGen, gAuraDep, gAuraEmpty, gAuraDepSingle, gAssimDep, gAssimEmpty])

#guard
  -- 3. `Interpreter/Player.lean` (`execInspectLibrary` `.outsideTheGame` and `execPlayer` `.choose`):
  --    departed `whoExpr` and empty `whoExpr` skip cleanly without prompting `p1` or falling back to `p0`.
  let g0 := (g3Base.change (.player p0 (.sideboard #[bearA, bearB]))).change (.player p1 (.sideboard #[bearA, bearB]))
  let g0 := insertObject g0 elfA p1 .exile
  let p1ExileId := (g0.objects.find? (fun o => o.zone == .exile && o.owner == p1)).get!.id
  let gGone := mustApplyRaw g0 p1 .concede
  let ctxLive : InterpCtx := { controller := p0, targets := #[Target.card p1ExileId], oneShotEffectId := ⟨904⟩ }
  let p1Owner : PlayerExpr := .ownerOf (.target 0)
  let mkOutside (who : PlayerExpr) : Instruction :=
    .player (.inspectLibrary {
      source := .outsideTheGame who 2
      action := .takeMatching .anyObject (.exact (.const 1)) (.hand .owner)
      rest := .leaveInPlace
    })
  let gOutDep := (gGone.runInstruction ctxLive (mkOutside p1Owner)).runUntilIdleOrPrompt 0
  let gOutEmpty := (gGone.runInstruction ctxLive (mkOutside noPlayer)).runUntilIdleOrPrompt 0
  let gChColorDep := (gGone.runInstruction ctxLive (.player (.choose p1Owner .color))).runUntilIdleOrPrompt 0
  let gChColorEmpty := (gGone.runInstruction ctxLive (.player (.choose noPlayer .color))).runUntilIdleOrPrompt 0
  let gChParEmpty := (gGone.runInstruction ctxLive (.player (.choose noPlayer .oddOrEven))).runUntilIdleOrPrompt 0
  let ok := #[gOutDep, gOutEmpty, gChColorDep, gChColorEmpty, gChParEmpty].all (fun g => g.pending == .none)
  mustHold "p33_playerDepartedChooser" ok &&
  mustHold "p33_playerDepartedChooser.replay"
    (replayOk #[gGone, gOutDep, gOutEmpty, gChColorDep, gChColorEmpty, gChParEmpty])

#guard
  -- 4. Empty explicit `copier?` / `beneficiary?` skip cleanly (no fallback to living `ctx.controller`)
  --    across `Interpreter/Stack.lean`, `Interpreter/MoveZoneHelpers.lean`, and `Interpreter/Common.lean`.
  let (gSt, boltId) := putTargetedSpellOnStack g3Base p0 (boltDef "P33 Bolt") (Target.player p1)
  let gEx0 := insertObject gSt (boltDef "P33 Exiled Bolt") p0 .exile
  let exBoltId := (gEx0.objects.find? (fun o => o.zone == .exile && o.name == "P33 Exiled Bolt")).get!.id
  let gHand0 := insertObject gSt (boltDef "P33 Hand Bolt") p0 (.hand p0)
  let handBoltId := (gHand0.player p0).hand.back!
  let ctx : InterpCtx := { controller := p0, targets := #[Target.card handBoltId], oneShotEffectId := ⟨905⟩ }
  -- (a) `.copyStackObject` (`chooseOne = false` and `chooseOne = true`) with empty explicit `copier?`:
  let gCpAll := (gSt.runInstruction ctx
    (.stack (.copyStackObject (.inZones .stack .anyObject) (.const 1) true (some noPlayer) false))).runUntilIdleOrPrompt 0
  let gCpOne := (gSt.runInstruction ctx
    (.stack (.copyStackObject (.inZones .stack .anyObject) (.const 1) true (some noPlayer) true))).runUntilIdleOrPrompt 0
  -- (b) `.mayCastOrPlay` (`castNow = true`, `castNow = false`, `copyAndCast = true`) with empty `beneficiary?`:
  let exExpr : ObjectExpr := .inZones .exile (.named (.literal "P33 Exiled Bolt"))
  let gCastNow := (gEx0.runInstruction ctx
    (.stack (.mayCastOrPlay exExpr { beneficiary? := some noPlayer, castNow := true, freeCast := true }))).runUntilIdleOrPrompt 0
  let gGrantPerm := (gEx0.runInstruction ctx
    (.stack (.mayCastOrPlay exExpr { beneficiary? := some noPlayer, castNow := false, duration := .untilEndOfTurn }))).runUntilIdleOrPrompt 0
  let gCopyCast := (gEx0.runInstruction ctx
    (.stack (.mayCastOrPlay exExpr { beneficiary? := some noPlayer, copyAndCast := true, freeCast := true }))).runUntilIdleOrPrompt 0
  -- (c) `MoveZone` exile with `grantPlayPerm?` (`grantPlayPermToMoved` + `offerResolutionCastOrPlay` + `finishCopyAndCastCopies`):
  let gMzGrant := (gHand0.runInstruction ctx
    (.moveZone (.target 0) .exile .exile
      { grantPlayPerm? := some { beneficiary? := some noPlayer, castNow := false, duration := .untilEndOfTurn } })).runUntilIdleOrPrompt 0
  let gMzCastNow := (gHand0.runInstruction ctx
    (.moveZone (.target 0) .exile .exile
      { grantPlayPerm? := some { beneficiary? := some noPlayer, castNow := true, freeCast := true } })).runUntilIdleOrPrompt 0
  let gMzCopyCast := (gHand0.runInstruction ctx
    (.moveZone (.target 0) .exile .exile
      { grantPlayPerm? := some { beneficiary? := some noPlayer, copyAndCast := true, freeCast := true } })).runUntilIdleOrPrompt 0
  let _ := boltId
  let _ := exBoltId
  let ok :=
    gCpAll.pending == .none && gCpAll.stack.size == gSt.stack.size &&
    gCpOne.pending == .none && gCpOne.stack.size == gSt.stack.size &&
    gCastNow.pending == .none &&
    gGrantPerm.pending == .none && gGrantPerm.activeEffects.size == gEx0.activeEffects.size &&
    gCopyCast.pending == .none && gCopyCast.objects.size == gEx0.objects.size &&
    gMzGrant.pending == .none && gMzGrant.activeEffects.size == gHand0.activeEffects.size &&
    gMzCastNow.pending == .none &&
    gMzCopyCast.pending == .none && gMzCopyCast.activeEffects.size == gHand0.activeEffects.size
  mustHold "p33_emptyExplicitCopierBeneficiary" ok &&
  mustHold "p33_emptyExplicitCopierBeneficiary.replay"
    (replayOk #[gSt, gCpAll, gCpOne, gEx0, gCastNow, gGrantPerm, gCopyCast, gHand0, gMzGrant, gMzCastNow, gMzCopyCast])

#guard
  -- 5. Non-random multi-Aura `PermanentOp.attachToPlayer`:
  --    preserves `candidatePool` across `remainingAuras` in BOTH `ResolutionChoices/Option.lean`
  --    AND `Leaving/Redirect.lean` (excluded opponent stays excluded, non-opponent `p0` stays
  --    legal, and `chooser != ctx.controller` uses `ctx.controller`'s candidate pool).
  let g0 := addPermanent (addPermanent g4Base (curseAuraDef "P33 Curse One") p0 p0) (curseAuraDef "P33 Curse Two") p0 p0
  let a1 := (g0.permanentsOf p0).find? (·.name == "P33 Curse One") |>.get!.id
  let a2 := (g0.permanentsOf p0).find? (·.name == "P33 Curse Two") |>.get!.id
  let g0 := g0.attachAuraToPlayer (g0.object! a1) p3 (cause := some testCause)
  let g0 := g0.attachAuraToPlayer (g0.object! a2) p3 (cause := some testCause)
  let bfAuras : ObjectExpr := .inZones .battlefield (.hasSubtype (.literal .aura))
  -- (a) `whoExpr` includes `p0` (non-opponent) and excludes `p3` (`#[p0, p1, p2]`):
  let exclP3 : PlayerExpr := .matching .anyPlayer (.not (.matchesExpr (.target 0)))
  let gA1 := (g0.runInstruction { controller := p0, targets := #[Target.player p3], oneShotEffectId := ⟨906⟩ }
    (.permanent (.attachToPlayer bfAuras exclP3 false))).runUntilIdleOrPrompt 0
  let a1PromptOk :=
    match gA1.pending with
    | .resolutionChoice q (.chooseOption (.attachAuraToPlayer oid opps rem pool)) =>
      q == p0 && oid == a1 && opps == #[p0, p1, p2] && rem == #[a2] && pool == #[p0, p1, p2]
    | _ => false
  -- Choose `p1` (index 1) for `a1`; follow-up prompt for `a2` MUST keep `#[p0, p1, p2]` (NOT `#[p1, p2, p3]`!):
  let gA2 := mustApplyRaw gA1 p0 (.chooseMode 1)
  let a2PromptOk :=
    match gA2.pending with
    | .resolutionChoice q (.chooseOption (.attachAuraToPlayer oid opps rem pool)) =>
      q == p0 && oid == a2 && opps == #[p0, p1, p2] && rem.isEmpty && pool == #[p0, p1, p2]
    | _ => false
  let gADone := mustApplyRaw gA2 p0 (.chooseMode 0) -- attach `a2` to `p0` (non-opponent!)
  let aDoneOk :=
    gADone.pending == .none &&
    (gADone.object! a1).attachedToPlayer == some p1 &&
    (gADone.object! a2).attachedToPlayer == some p0
  -- (b) `chooser != ctx.controller` (`.chosenBy (.target 0)` where `p1` chooses among `p0`'s opponents `#[p1, p2, p3]`):
  let p1ChoosesP0Opps : PlayerExpr := .chosenBy (.target 0) (.exact 1) { relation := .opponent, pred := .any }
  let gB1 := (g0.runInstruction { controller := p0, targets := #[Target.player p1], oneShotEffectId := ⟨907⟩ }
    (.permanent (.attachToPlayer bfAuras p1ChoosesP0Opps false))).runUntilIdleOrPrompt 0
  let b1PromptOk :=
    match gB1.pending with
    | .resolutionChoice q (.chooseOption (.attachAuraToPlayer oid opps rem pool)) =>
      q == p1 && oid == a1 && opps == #[p1, p2, p3] && rem == #[a2] && pool == #[p1, p2, p3]
    | _ => false
  let gB2 := mustApplyRaw gB1 p1 (.chooseMode 1) -- `p1` attaches `a1` to `p2`
  let b2PromptOk :=
    match gB2.pending with
    | .resolutionChoice q (.chooseOption (.attachAuraToPlayer oid opps rem pool)) =>
      q == p1 && oid == a2 && opps == #[p1, p2, p3] && rem.isEmpty && pool == #[p1, p2, p3]
    | _ => false
  -- (c) `Leaving/Redirect.lean`: `a1` only legal on `p1`, `a2` in `remainingAuras`, `candidatePool = #[p0, p2]`
  --     (excludes `p3`, includes `p0`). When `p1` leaves, `Redirect` advances to `a2` with `#[p0, p2]`,
  --     and when `p2` also leaves, `a2` auto-attaches to `p0` (never excluded `p3`)!
  let gC0 := g0.change (.pending (.resolutionChoice p0 (.chooseOption (.attachAuraToPlayer a1 #[p1] #[a2] #[p0, p2]))))
  let gC1 := mustApplyRaw gC0 p1 .concede
  let c1Ok :=
    match gC1.pending with
    | .resolutionChoice q (.chooseOption (.attachAuraToPlayer oid opps rem pool)) =>
      q == p0 && oid == a2 && opps == #[p0, p2] && rem.isEmpty && pool == #[p0, p2]
    | _ => false
  let gC2 := mustApplyRaw gC1 p2 .concede
  let c2Ok :=
    gC2.pending == .none &&
    (gC2.object! a2).attachedToPlayer == some p0
  -- (d) `atRandom = true` multi-Aura `.attachToPlayer` with `whoExpr = .triggerPlayer .actor`:
  --     when `p1` concedes during `a1`'s random choice (`#[p1, p2]`), `a1` auto-attaches to `p2`,
  --     and `ContStep`'s `.attachAuraToRandomPlayer` rest loop filters departed `p1` out of
  --     `whoExpr` so `a2` ALSO auto-attaches to living `p2` (never attaching to or rolling with `p1`).
  let randCtx : InterpCtx := {
    controller := p0
    triggerPlayers := #[(.actor, p1), (.actor, p2)]
    oneShotEffectId := ⟨910⟩
  }
  let gD1 := (g0.runInstruction randCtx
    (.permanent (.attachToPlayer bfAuras (.triggerPlayer .actor) true))).runUntilIdleOrPrompt 0
  let d1Ok := gD1.pending == .resolveRandom (.chooseIndex 2)
  let gD2 := mustApplyRaw gD1 p1 .concede
  let d2Ok :=
    gD2.pending == .none &&
    (gD2.object! a1).attachedToPlayer == some p2 &&
    (gD2.object! a2).attachedToPlayer == some p2
  mustHold "p33_attachAuraToPlayerCandidatePool"
    (a1PromptOk && a2PromptOk && aDoneOk && b1PromptOk && b2PromptOk && c1Ok && c2Ok && d1Ok && d2Ok) &&
  mustHold "p33_attachAuraToPlayerCandidatePool.replay"
    (replayOk #[g0, gA1, gA2, gADone, gB1, gB2, gC0, gC1, gC2, gD1, gD2])

#guard
  -- 6. Multi-spell `.copyStackObject` (`chooseOne = false`, `mayNewTargets = true`) and
  --    `.chooseNewTargets` (`optional = true` and `optional = false`) accumulate all targeted
  --    stack copies/spells into ONE `.retargetStackObjects` prompt (plus departed controller guard).
  let (g1, bolt1) := putTargetedSpellOnStack g3Base p0 (boltDef "P33 Bolt One") (Target.player p1)
  let (g2, bolt2) := putTargetedSpellOnStack g1 p0 (boltDef "P33 Bolt Two") (Target.player p1)
  let ctx : InterpCtx := { controller := p0, oneShotEffectId := ⟨908⟩ }
  -- (a) `.copyStackObject` copies BOTH spells and opens ONE `.retargetStackObjects` with 2 copies:
  let gCp1 := (g2.runInstruction ctx
    (.stack (.copyStackObject (.inZones .stack .anyObject) (.const 1) true none false))).runUntilIdleOrPrompt 0
  let (cpPromptOk, copy1Id, copy2Id) :=
    match gCp1.pending with
    | .resolutionChoice q (.retargetStackObjects cs 0 #[] true false) =>
      if q == p0 && cs.size == 2 then (true, cs[0]!, cs[1]!) else (false, ⟨0⟩, ⟨0⟩)
    | _ => (false, ⟨0⟩, ⟨0⟩)
  let gCp2 := mustApplyRaw gCp1 p0 (.chooseMode p2.idx) -- retarget copy1 -> p2
  let gCpDone := mustApplyRaw gCp2 p0 (.chooseMode p0.idx) -- retarget copy2 -> p0
  let cpOk :=
    cpPromptOk &&
    gCpDone.pending == .none &&
    (gCpDone.stackEntry? copy1Id).map (·.targets) == some #[Target.player p2] &&
    (gCpDone.stackEntry? copy2Id).map (·.targets) == some #[Target.player p0]
  -- (b) `.chooseNewTargets` (`optional = true`) covers BOTH spells in one prompt:
  let gOpt1 := (g2.runInstruction ctx
    (.stack (.chooseNewTargets (.inZones .stack .anyObject) true))).runUntilIdleOrPrompt 0
  let optPromptOk :=
    match gOpt1.pending with
    | .resolutionChoice q (.retargetStackObjects cs 0 _ false false) => q == p0 && cs == #[bolt1, bolt2]
    | _ => false
  let gOpt2 := mustApplyRaw gOpt1 p0 (.chooseMode p2.idx)
  let gOptDone := mustApplyRaw gOpt2 p0 .decline -- keep bolt2 unchanged
  let optOk :=
    optPromptOk &&
    gOptDone.pending == .none &&
    (gOptDone.stackEntry? bolt1).map (·.targets) == some #[Target.player p2] &&
    (gOptDone.stackEntry? bolt2).map (·.targets) == some #[Target.player p1]
  -- (c) `.chooseNewTargets` (`optional = false`, `mustChange = true`) covers BOTH spells & enforces CR 115.7a:
  let gReq1 := (g2.runInstruction ctx
    (.stack (.chooseNewTargets (.inZones .stack .anyObject) false))).runUntilIdleOrPrompt 0
  let reqPromptOk :=
    match gReq1.pending with
    | .resolutionChoice q (.retargetStackObjects cs 0 _ true true) => q == p0 && cs == #[bolt1, bolt2]
    | _ => false
  let gReq2 := mustApplyRaw gReq1 p0 (.chooseMode p2.idx)
  let reqDeclineRejected := match gReq2.apply p0 .decline with | .error _ => true | .ok _ => false
  let gReqDone := mustApplyRaw gReq2 p0 (.chooseMode p0.idx)
  let reqOk :=
    reqPromptOk && reqDeclineRejected &&
    gReqDone.pending == .none &&
    (gReqDone.stackEntry? bolt1).map (·.targets) == some #[Target.player p2] &&
    (gReqDone.stackEntry? bolt2).map (·.targets) == some #[Target.player p0]
  -- (d) Departed controller on `.chooseNewTargets` skips cleanly:
  let gDep := mustApplyRaw g2 p1 .concede
  let gDepRetarg := (gDep.runInstruction { controller := p1, oneShotEffectId := ⟨909⟩ }
    (.stack (.chooseNewTargets (.inZones .stack .anyObject) true))).runUntilIdleOrPrompt 0
  let depOk := gDepRetarg.pending == .none
  mustHold "p33_multiSpellCopyAndRetarget" (cpOk && optOk && reqOk && depOk) &&
  mustHold "p33_multiSpellCopyAndRetarget.replay"
    (replayOk #[g2, gCp1, gCp2, gCpDone, gOpt1, gOpt2, gOptDone, gReq1, gReq2, gReqDone, gDep, gDepRetarg])

#guard
  -- 7. PR #820 omitted-default-argument leave/decline fixes:
  --    (a) Multi-die `.rollDie` (`count = 3`) in APNAP (`p1, p2, p0`) controlled by `p0`:
  --        - `p1` concedes on die #1 (`remaining = 2 > 0`) -> pops stale `.rollDie` and advances to `p2`.
  --        - `p2` rolls die #1 -> `afterRandom == .continueInterpreter p2` (not `p0`!).
  --        - `p2` concedes on die #2 (`remaining = 1, oddAcc + evenAcc = 1`) -> pops stale `.rollDie`
  --          and advances to `p0`, who finishes all 3 dice cleanly.
  --        - Also controller `p0` concedes on die #1 of a 2-die roll -> pops stale frame cleanly.
  --    (b) Multi-creature `.connive` (`count = 2 != 1`): `p0` (active, `st.ctx.controller`) concedes
  --        while discarding -> `deliverInterpDecline` matches `.afterConniveLoop rem ..` and preserves
  --        `p1`'s 2-card connive!
  let g0 := withTurnOf g4Base p1 -- APNAP: p1, p2, p3, p0
  let multiDieEff : Effect := {
    body := .player (.rollDie (.matching .anyPlayer .any) 6 (.const 3))
  }
  let gR1 := g0.applyEffect p0 multiDieEff #[]
  let r1Ok := gR1.pending == .resolveRandom (.chooseIndex 6) && gR1.afterRandom == .continueInterpreter p1
  let gR2 := mustApplyRaw gR1 p1 .concede -- p1 leaves on die #1 (`remaining = 2`)
  let r2Ok := gR2.pending == .resolveRandom (.chooseIndex 6) && gR2.afterRandom == .continueInterpreter p2
  let gR3 := mustSupplyIndex gR2 2 -- p2 rolls die #1 -> 3 (oddAcc = 1, remaining = 1)
  let r3Ok := gR3.pending == .resolveRandom (.chooseIndex 6) && gR3.afterRandom == .continueInterpreter p2
  let gR4 := mustApplyRaw gR3 p2 .concede -- p2 leaves on die #2 (`remaining = 1, oddAcc = 1`)
  let r4Ok := gR4.pending == .resolveRandom (.chooseIndex 6) && gR4.afterRandom == .continueInterpreter p3
  let gR5 := mustSupplyIndex (mustSupplyIndex (mustSupplyIndex gR4 0) 1) 2 -- p3 rolls 3 dice
  let r5Ok := gR5.pending == .resolveRandom (.chooseIndex 6) && gR5.afterRandom == .continueInterpreter p0
  let gRDone := mustSupplyIndex (mustSupplyIndex (mustSupplyIndex gR5 0) 1) 2 -- p0 rolls 3 dice
  let rDoneOk := r5Ok && gRDone.pending == .none && gRDone.afterRandom == .none
  -- Controller `p0` leaves on die #1 of a 2-die roll:
  let selfMultiDie : Effect := { body := .player (.rollDie .you 6 (.const 2)) }
  let gSelf1 := g3Base.applyEffect p0 selfMultiDie #[]
  let gSelfGone := mustApplyRaw gSelf1 p0 .concede
  let selfDieOk :=
    gSelfGone.pending == .none && gSelfGone.afterRandom == .none && gSelfGone.topInterp?.isNone
  -- (b) Multi-creature `.connive` (`count = 2 != 1`) when `p0` (`st.ctx.controller`) concedes:
  let gC0 := addPermanent (addPermanent (clearLibrary (clearLibrary g3Base p0) p1) bearA p0 p0) bearB p1 p1
  let p1BearId := (gC0.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let gC0 := pushOnTopOfLibrary (pushOnTopOfLibrary gC0 p0 #[bearA, bearB]) p1 #[bearC, elfA]
  let connive2Eff : Effect := {
    body := .player (.connive (.inZones .battlefield (.hasType .creature)) (.const 2))
  }
  let gC1 := gC0.applyEffect p0 connive2Eff #[]
  let c1PromptOk :=
    match gC1.pending with
    | .resolutionChoice q (.chooseObjects _) => q == p0
    | _ => false
  let gC2 := mustApplyRaw gC1 p0 .concede
  let c2PromptOk :=
    match gC2.pending with
    | .resolutionChoice q (.chooseObjects spec) => q == p1 && spec.candidates.size == 2
    | _ => false
  let p1Hand := (gC2.player p1).hand
  let gCDone := mustApplyRaw gC2 p1 (.choosePermanents p1Hand)
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.object! p1BearId).status.plusOnePlusOne == 2
  mustHold "p33_rollDieAndConniveDefaultArgLeave"
    (r1Ok && r2Ok && r3Ok && r4Ok && rDoneOk && selfDieOk && c1PromptOk && c2PromptOk && cDoneOk) &&
  mustHold "p33_rollDieAndConniveDefaultArgLeave.replay"
    (replayOk #[g0, gR1, gR2, gR3, gR4, gR5, gRDone, gSelf1, gSelfGone, gC0, gC1, gC2, gCDone])

end Part33G1

end Phase33Regressions

end Mtg.Engine.EventTests
