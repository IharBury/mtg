import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part28n.lean
namespace Mtg.Engine.EventTests.Shard1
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part28o.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 35 Regressions (Defect #42):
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

end Mtg.Engine.EventTests.Shard2

-- Merged from Part28p.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 37 Regressions — Part A (Defect #44):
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

end Mtg.Engine.EventTests.Shard3

-- Merged from Part28q.lean
namespace Mtg.Engine.EventTests.Shard4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 37 Regressions — Part B (Defect #44):
- `Leaving/Redirect.lean`:
  - `chooseRandomTriggerTarget` empty-candidates removal (CR 603.3d) + trigger advancement
  - multi-flip `.flipCoin` stale `.afterRandomIndex` frame pop & `landsOnly = true` `.cardName`
    departure cleanup
  - `chooseCasualtySacrifice`, `chooseEscalateTap` (`requireUntapped := true`), and
    `choosePreUnattach` departed-permanent pruning and advance/reversal
  - `finishSearch` *Opposition Agent* external-controller transfer vs searcher/libOwner departure
  - `.searchHandOrGraveyard` & `.tapOrUntap` leave-redirect parity
- `Layers/ReplacementLoop.lean` `replacementPairCommutes` non-commutativity for side-effecting
  and partial preventions (*Comeuppance*, *Nine Lives*, *Panther Habit*, *Hyperion*)
- APNAP pause-safe multi-player `.populate` (`execPopulateLoopStep` / `afterPopulateLoop`)
- Chained *Comeuppance* creature deal-backs across CR 616.1 replacement pauses in both
  `Damage.dealDamageToPlayer` and `Combat.dealAssignedCombatDamageWith` -/
section Phase37RegressionsB

namespace Part37B

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P37B Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P37B Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def balothA : CardDef := creature "P37B Baloth A" (ManaCost.ofGeneric 4) #[.beast] 4 4
private def balothB : CardDef := creature "P37B Baloth B" (ManaCost.ofGeneric 4) #[.beast] 4 4
private def landA : CardDef := { name := "P37B Plains A", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P37B Island B", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def tokenBearA : CardDef := { bearA with isToken := true, name := "P37B Token Bear A" }
private def tokenBearB : CardDef := { bearB with isToken := true, name := "P37B Token Bear B" }

private def oppAgentDef : CardDef := {
  creature "P37B Opposition Agent" (ManaCost.ofGeneric 3) #[.human, .rogue] 3 2 with
  staticAbilities := #[
    .ruleModifying none (.player (.controlWhileSearching .opponent)),
    .replacement none (.exileFoundWhileSearching .opponent true true)
  ]
}

private def casualtySpell : CardDef := {
  name := "P37B Casualty Spell"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  keywords := #[.counted .casualty 2]
  spellAbility := some { effect := { body := .life (.gain .you (.const 2)) } }
}

private def escalateTapSpell : CardDef := {
  name := "P37B Escalate Spell"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  keywords := #[.escalate { items := #[.tapObjects (.count (.const 1)) (.hasType .creature)] }]
  spellAbility := some {
    effect := {
      body := .chooseModes {
        modes := #[
          { body := .life (.gain .you (.const 1)) },
          { body := .life (.gain .you (.const 2)) },
          { body := .life (.gain .you (.const 3)) }
        ]
        minModes := .const 1
        maxModes := .const 3
      }
    }
  }
}

private def equipA : CardDef := {
  name := "P37B Shield A"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
  subtypes := #[.equipment]
}

private def equipB : CardDef := {
  name := "P37B Shield B"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
  subtypes := #[.equipment]
}

private def unattachHero : CardDef := {
  creature "P37B Thrower" (ManaCost.ofGeneric 3) #[.human, .soldier] 4 4 with
  activatedAbilities := #[{
    cost := { items := #[.unattach (.count (.const 1)) (.hasSubtype (.literal .equipment)) .self] }
    effect := {
      targets := {
        slots := #[{
          domain := .anyTarget
          count := .upTo 3
          division? := some (.damage, .objectStat .manaValue .costPaidObjects)
        }]
      }
      body := .damage (.deal .this (.targetSlot 0) (.objectStat .manaValue .costPaidObjects) { divided := true })
    }
  }]
}

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part37B apply failed: {e}"

private def settle (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || (g.pending == .none && g.stack.isEmpty) then g
    else settle (applyIdle g) n

private def withColorlessMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n (cause := some testCause)

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part37B supplyIndex {i} failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def putPendingTrigger (g : Game) (ctrl : PlayerId) (srcId : ObjectId)
    (eff : Effect) (announced : Bool := false) : Game × ObjectId :=
  let trigAb : TriggeredAbility := {
    word := .whenever
    pattern := .zoneChange (.sameAs .this) .any .battlefield
    effect := eff
  }
  let (g, trigObj) := g.allocObject { name := "P37B Trigger", types := #[] } ctrl .stack
    (controller := some ctrl) (abilityEffect := some eff)
    (triggeredAbility := some trigAb) (sourceId := some srcId)
  let tid := trigObj.id
  let g := g.change (.pushStack {
    objectId := tid, controller := ctrl, targets := #[], targetsAnnounced := announced })
  (g, tid)

#guard
  -- 1. `Leaving/Redirect.lean` `chooseRandomTriggerTarget` empty-candidates removal (CR 603.3d):
  --    When `p1`'s departure removes the sole candidate of an `atRandom`-targeted trigger `tid1`,
  --    `tid1` ceases to exist and the next trigger `tid2` needing targets opens `.chooseTargets p0`.
  let g0 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p1) balothA p2 p2
  let src0 := (g0.permanentsOf p0)[0]!.id
  let p1Bear := (g0.permanentsOf p1)[0]!.id
  let eff1 : Effect := {
    targets := { slots := #[{ domain := .object .battlefield (.hasType .creature), count := .exact 1, atRandom := true }] }
    body := .life (.gain .you (.const 1))
  }
  let eff2 : Effect := {
    targets := { slots := #[{ domain := .object .battlefield (.hasType .creature), count := .exact 1 }] }
    body := .life (.gain .you (.const 2))
  }
  let (g1, tid1) := putPendingTrigger g0 p0 src0 eff1
  let (g2, tid2) := putPendingTrigger g1 p0 src0 eff2
  let g3 := g2.changes #[
    .pushContinuationFrame {},
    .afterRandom (.chooseRandomTriggerTarget p0 tid1 none),
    .pending (.resolveRandom (.chooseObject #[p1Bear]))
  ]
  let gAfter := mustApplyRaw g3 p1 .concede
  let ok :=
    (gAfter.findObject? tid1).isNone &&
    !gAfter.stack.any (·.objectId == tid1) &&
    gAfter.stack.any (·.objectId == tid2) &&
    gAfter.afterRandom == .none &&
    gAfter.pending == .chooseTargets p0
  mustHold "p37_redirectChooseRandomTriggerTargetEmpty" ok &&
  mustHold "p37_redirectChooseRandomTriggerTargetEmpty.replay" (replayOk #[g3, gAfter])

#guard
  -- 2. `Leaving/Redirect.lean` multi-flip `.flipCoin` stale frame pop & `landsOnly = true` `.cardName`:
  --    (a) When `p1` departs mid-multi-coin flip (`remaining > 0 || headsAcc > 0`),
  --        `redirectResolveRandomAfterLeaveWith` clears `.pending`/`.afterRandom` AND pops the
  --        stale `.afterRandomIndex (.flipCoin ..)` frame off `st.stack`.
  --    (b) When `p1` departs while prompted for `OptionChoiceKind.cardName` with `landsOnly = true`,
  --        `g.pending` is cleared rather than stranded on departed `p1`.
  let ctxFlip : InterpCtx := { controller := p0, oneShotEffectId := ⟨981⟩ }
  let gF0 := ((g3Base.change (.pending .none)).runInstruction ctxFlip
    (.player (.flipCoin (.matching .opponent .any) (.const 3)))).runUntilIdleOrPrompt 0
  let gF1 := mustSupplyIndex gF0 0
  let midFlipOk :=
    gF1.pending == .resolveRandom (.chooseIndex 2) &&
    gF1.topInterp?.any fun st =>
      match st.stack.back? with
      | some (.afterRandomIndex (.flipCoin q _ _ _ rem acc) _) => q == p1 && rem == 1 && acc == 1
      | _ => false
  let gF2 := mustApplyRaw gF1 p1 .concede
  let afterFlipOk :=
    !gF2.tasks.any fun tf =>
      match tf with
      | .interp st =>
        st.stack.any fun
          | .afterRandomIndex (.flipCoin q ..) _ => q == p1
          | _ => false
      | _ => false
  let gCardName0 := g3Base.beginResolutionChoice p1
    (.chooseOption (.cardName none "choose a land card name" true))
    "Bob chooses a land card name"
  let gCardName1 := mustApplyRaw gCardName0 p1 .concede
  let cardNameOk :=
    match gCardName1.pending with
    | .resolutionChoice q (.chooseOption (.cardName ..)) => q != p1
    | _ => true
  mustHold "p37_redirectMultiFlipCoinAndLandsOnlyCardName" (midFlipOk && afterFlipOk && cardNameOk) &&
  mustHold "p37_redirectMultiFlipCoinAndLandsOnlyCardName.replay"
    (replayOk #[gF0, gF1, gF2, gCardName0, gCardName1])

#guard
  -- 3. `Leaving/Redirect.lean` `chooseCasualtySacrifice`, `chooseEscalateTap`, & `choosePreUnattach`:
  --    (a) `.chooseCasualtySacrifice`: prunes stolen departed creature owned by `p1`; when no
  --        legal candidate survives, advances `casualtyAnnounced` and resumes the proposal.
  --    (b) `.chooseEscalateTap`: `ProposalResume` sets `requireUntapped := true`; departing `p1`
  --        narrows candidates & updates `autoResolveOnSingle`, or reverses the proposal when
  --        surviving candidates fall below `extra`.
  --    (c) `.choosePreUnattach`: departing `p1` narrows attached Equipment candidates, or
  --        reverses the proposal when no attached Equipment survives.
  let g0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p0
  let p0Bear := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let stolenBear := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  -- (a1) Casualty with 2 creatures (1 own + 1 stolen from p1) -> p1 leaves -> narrows to `[p0Bear]`:
  let gCasA0 := withColorlessMana (insertObject g0 casualtySpell p0 (.hand p0)) p0 2
  let casIdA := (gCasA0.player p0).hand.back!
  let gCasA1 := mustApplyRaw gCasA0 p0 (.cast casIdA)
  let gCasA2 := mustApplyRaw gCasA1 p1 .concede
  let casNarrowOk :=
    match gCasA2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.candidates == #[p0Bear] &&
      (match spec.action with | .chooseCasualtySacrifice _ 2 => true | _ => false)
    | _ => false
  -- (a2) Casualty with ONLY stolen creature owned by p1 -> p1 leaves -> advances past casualty:
  let gCasB0 := addPermanent g3Base bearB p1 p0
  let gCasB0 := withColorlessMana (insertObject gCasB0 casualtySpell p0 (.hand p0)) p0 2
  let casIdB := (gCasB0.player p0).hand.back!
  let gCasB1 := mustApplyRaw gCasB0 p0 (.cast casIdB)
  let casStackIdB? := gCasB1.proposedSpell.map (·.spellId)
  let gCasB2 := mustApplyRaw gCasB1 p1 .concede
  let casAdvanceOk :=
    (match casStackIdB? with
     | some sid =>
       gCasB2.proposedSpell.any (fun prop => prop.casualtyAnnounced && prop.spellId == sid) ||
       (gCasB2.proposedSpell.isNone && gCasB2.stack.any (·.objectId == sid))
     | none => false) &&
    (match gCasB2.pending with
     | .resolutionChoice _ (.chooseObjects { action := .chooseCasualtySacrifice .., .. }) => false
     | _ => true)
  -- (b1) Escalate tap (`extra = 1`) with 1 own + 1 stolen -> p1 leaves -> narrows & sets `autoResolveOnSingle`:
  let gEscA0 := withColorlessMana (insertObject g0 escalateTapSpell p0 (.hand p0)) p0 2
  let escIdA := (gEscA0.player p0).hand.back!
  let gEscA1 := mustApplyRaw (mustApplyRaw (mustApplyRaw gEscA0 p0 (.cast escIdA)) p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gEscA2 := mustApplyRaw gEscA1 p0 .decline
  let escReqUntappedOk :=
    match gEscA2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.requireUntapped && spec.candidates.size == 2 && !spec.autoResolveOnSingle
    | _ => false
  let gEscA3 := mustApplyRaw gEscA2 p1 .concede
  let escNarrowOk :=
    match gEscA3.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.requireUntapped && spec.candidates == #[p0Bear] && spec.autoResolveOnSingle
    | _ => false
  -- (b2) Escalate tap (`extra = 2`) with 1 own + 1 stolen -> p1 leaves -> reverses proposal cleanly:
  let gEscB1 := mustApplyRaw gEscA1 p0 (.chooseMode 2)
  let gEscB2 := mustApplyRaw gEscB1 p1 .concede
  let escReverseOk :=
    gEscB2.proposedSpell.isNone &&
    (gEscB2.player p0).hand.any (fun id => (gEscB2.findObject? id).any (·.name == escalateTapSpell.name))
  -- (c1) Pre-unattach with 1 own + 1 stolen Equipment -> p1 leaves -> narrows to `[ownEq]`:
  let gUn0 := addPermanent (addPermanent (addPermanent g3Base unattachHero p0 p0) equipA p0 p0) equipB p1 p0
  let heroId := (gUn0.permanentsOf p0).find? (·.name == unattachHero.name) |>.get!.id
  let ownEq := (gUn0.permanentsOf p0).find? (·.name == equipA.name) |>.get!.id
  let stolenEq := (gUn0.permanentsOf p0).find? (·.name == equipB.name) |>.get!.id
  let gUn0 := (gUn0.attachSourceTo (gUn0.object! ownEq) (gUn0.object! heroId) (cause := some testCause)).attachSourceTo
    (gUn0.object! stolenEq) (gUn0.object! heroId) (cause := some testCause)
  let gUn1 := mustApplyRaw gUn0 p0 (.activate heroId 0)
  let gUn2 := mustApplyRaw gUn1 p1 .concede
  let unattachNarrowOk :=
    match gUn2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.candidates == #[ownEq] &&
      (match spec.action with | .choosePreUnattach _ => true | _ => false)
    | _ => false
  -- (c2) Pre-unattach with 2 stolen Equipment owned by p1 -> p1 leaves -> reverses proposal:
  let gUnR0 := addPermanent (addPermanent (addPermanent g3Base unattachHero p0 p0) equipA p1 p0) equipB p1 p0
  let heroIdR := (gUnR0.permanentsOf p0).find? (·.name == unattachHero.name) |>.get!.id
  let stEqA := (gUnR0.permanentsOf p0).find? (·.name == equipA.name) |>.get!.id
  let stEqB := (gUnR0.permanentsOf p0).find? (·.name == equipB.name) |>.get!.id
  let gUnR0 := (gUnR0.attachSourceTo (gUnR0.object! stEqA) (gUnR0.object! heroIdR) (cause := some testCause)).attachSourceTo
    (gUnR0.object! stEqB) (gUnR0.object! heroIdR) (cause := some testCause)
  let gUnR1 := mustApplyRaw gUnR0 p0 (.activate heroIdR 0)
  let gUnR2 := mustApplyRaw gUnR1 p1 .concede
  let unattachReverseOk :=
    gUnR2.proposedSpell.isNone &&
    gUnR2.pending == .none
  let _ := stolenBear
  mustHold "p37_redirectCasualty.narrow" casNarrowOk &&
  mustHold "p37_redirectCasualty.advance" casAdvanceOk &&
  mustHold "p37_redirectEscalate.reqUntapped" escReqUntappedOk &&
  mustHold "p37_redirectEscalate.narrow" escNarrowOk &&
  mustHold "p37_redirectEscalate.reverse" escReverseOk &&
  mustHold "p37_redirectPreUnattach.narrow" unattachNarrowOk &&
  mustHold "p37_redirectPreUnattach.reverse" unattachReverseOk &&
  mustHold "p37_redirectCasualtyEscalatePreUnattach.replay"
    (replayOk #[gCasA1, gCasA2, gCasB1, gCasB2, gEscA2, gEscA3, gEscB1, gEscB2,
      gUn1, gUn2, gUnR1, gUnR2])

#guard
  -- 4. `Leaving/Redirect.lean` `finishSearch` *Opposition Agent* searcher vs external controller
  --    and library-owner departures:
  --    (a) External controller (`p1`) leaves while `p0` searches `p0`'s library -> control transfers
  --        back to `p0` with `exileForController? := none`, so `p0` puts the found card into hand.
  --    (b) Searcher (`p0`) leaves while `p1` controls the search -> prompt clears cleanly.
  --    (c) Library owner (`p2`) leaves during cross-library search by `p0` -> prompt clears cleanly.
  let g0 := addPermanent (pushOnTopOfLibrary g3Base p0 #[landA, landB, bearA]) oppAgentDef p1 p1
  let bearLibId := (g0.objects.find? (·.name == bearA.name)).get!.id
  let gSearch := (g0.change (.pending .none)).beginLibrarySearchObj p0 (·.name == bearA.name) "creature" .hand 1
  let startOppAgentOk :=
    match gSearch.pending with
    | .resolutionChoice q (.chooseObjects {
        action := .finishSearch _ _ _ _ _ _ _ _ (some (ec, true)) (some s), .. }) =>
      q == p1 && ec == p1 && s == p0
    | _ => false
  -- (a) External controller `p1` concedes -> transfers to `p0` with no exile override:
  let gAfterP1 := mustApplyRaw gSearch p1 .concede
  let transferredOk :=
    match gAfterP1.pending with
    | .resolutionChoice q (.chooseObjects {
        candidates := cands,
        action := .finishSearch _ _ _ _ _ _ _ _ none none, .. }) =>
      q == p0 && cands.contains bearLibId
    | _ => false
  let gP0Picked := mustApplyRaw gAfterP1 p0 (.choosePermanents #[bearLibId])
  let p0GotCardOk :=
    (gP0Picked.player p0).hand.any (fun id => (gP0Picked.findObject? id).any (·.name == bearA.name))
  -- (b) Searcher `p0` concedes while `p1` is answering -> prompt clears cleanly:
  let gAfterP0 := mustApplyRaw gSearch p0 .concede
  let searcherLeftOk :=
    match gAfterP0.pending with
    | .resolutionChoice _ (.chooseObjects { action := .finishSearch .., .. }) => false
    | _ => true
  -- (c) Library owner `p2` concedes while `p0` searches `p2`'s library -> prompt clears cleanly:
  let gCross0 := pushOnTopOfLibrary g3Base p2 #[landA, landB, bearB]
  let gCross1 := (gCross0.change (.pending .none)).beginLibrarySearchObj p0 (·.name == bearB.name) "creature" .hand 1
    (libraryOwner? := some p2)
  let gCross2 := mustApplyRaw gCross1 p2 .concede
  let libOwnerLeftOk :=
    match gCross2.pending with
    | .resolutionChoice _ (.chooseObjects { action := .finishSearch .., .. }) => false
    | _ => true
  mustHold "p37_redirectFinishSearchOppositionAgent"
    (startOppAgentOk && transferredOk && p0GotCardOk && searcherLeftOk && libOwnerLeftOk) &&
  mustHold "p37_redirectFinishSearchOppositionAgent.replay"
    (replayOk #[gSearch, gAfterP1, gP0Picked, gAfterP0, gCross1, gCross2])

#guard
  -- 5. `Leaving/Redirect.lean` `.searchHandOrGraveyard` and `.tapOrUntap` departures:
  --    (a) When `q == p1` leaves during `.searchHandOrGraveyard` over living `libOwner = p0`
  --        (`shufflesLibrary = true`), `p0`'s library still shuffles.
  --    (b) When `libOwner = p1` leaves during `p0`'s `.searchHandOrGraveyard`, prompt clears.
  --    (c) When `p1` leaves during `p0`'s `.tapOrUntap`: partial list narrows to surviving `p2`
  --        permanents; all-departed list clears prompt cleanly.
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary g3Base p0 #[landA, landB, bearA]) p1 #[landA, bearB]
  let p0Bear := (g0.objects.find? (·.name == bearA.name)).get!.id
  let p1Bear := (g0.objects.find? (·.name == bearB.name)).get!.id
  let gHg1 := g0.beginResolutionChoice p1
    (.chooseOption (.searchHandOrGraveyard #[p0Bear] p0 true none testCause))
  let gHg1After := mustApplyRaw gHg1 p1 .concede
  let hgShuffleOk :=
    match gHg1After.pending with
    | .resolveRandom (.shuffleLibrary q) => q == p0
    | _ => false
  let gHg2 := g0.beginResolutionChoice p0
    (.chooseOption (.searchHandOrGraveyard #[p1Bear] p1 true none testCause))
  let gHg2After := mustApplyRaw gHg2 p1 .concede
  let hgOwnerLeftOk :=
    match gHg2After.pending with
    | .resolutionChoice _ (.chooseOption (.searchHandOrGraveyard ..)) => false
    | _ => true
  let gTap0 := addPermanent (addPermanent g3Base bearA p1 p1) bearB p2 p2
  let t1 := (gTap0.permanentsOf p1)[0]!.id
  let t2 := (gTap0.permanentsOf p2)[0]!.id
  let gTapPartial := gTap0.beginResolutionChoice p0
    (.chooseOption (.tapOrUntap #[t1, t2] testCause))
  let gTapPartialAfter := mustApplyRaw gTapPartial p1 .concede
  let tapNarrowOk :=
    match gTapPartialAfter.pending with
    | .resolutionChoice q (.chooseOption (.tapOrUntap ids _ _)) => q == p0 && ids == #[t2]
    | _ => false
  let gTapAllGone := gTap0.beginResolutionChoice p0
    (.chooseOption (.tapOrUntap #[t1] testCause))
  let gTapAllGoneAfter := mustApplyRaw gTapAllGone p1 .concede
  let tapClearOk :=
    match gTapAllGoneAfter.pending with
    | .resolutionChoice _ (.chooseOption (.tapOrUntap ..)) => false
    | _ => true
  mustHold "p37_redirectSearchHandOrGraveyardAndTapOrUntap"
    (hgShuffleOk && hgOwnerLeftOk && tapNarrowOk && tapClearOk) &&
  mustHold "p37_redirectSearchHandOrGraveyardAndTapOrUntap.replay"
    (replayOk #[gHg1, gHg1After, gHg2, gHg2After, gTapPartial, gTapPartialAfter, gTapAllGone, gTapAllGoneAfter])

#guard
  -- 6. CR 616.1 `replacementPairCommutes` non-commutativity for side-effecting & partial preventions
  --    (*Comeuppance*, *Nine Lives*, *Panther Habit*, *Hyperion*) and live `Pending.chooseReplacement`:
  let mkPrev (k : PreventionKind) : ReplacementOrPrevention :=
    .prevention { id := { kind := .preventAllDamageToPlayer, object := none }, affectedPlayer := p0, kind := k }
  let mkRepl (k : ReplacementKind) : ReplacementOrPrevention :=
    .replacement { id := { kind := .multiplyDamage, object := none }, affectedPlayer := p0, kind := k }
  let mult := mkRepl (.multiplyDamage none 2)
  let add1 := mkRepl (.addNoncombatDamage none 1)
  let plainPrev := mkPrev (.preventAllDamageToPlayer p0)
  let panther := mkPrev (.preventDamagePutCounters ⟨10⟩ .plusOnePlusOne)
  let comeuppancePl := mkPrev (.preventDamageToPlayerWith p0 none true none)
  let comeuppancePerm := mkPrev (.preventDamageToMatchingDealBack { zones := .battlefield, pred := .anyObject } none p0 true)
  let nineLives := mkPrev (.preventDamageToPlayerWith p0 none false (some .incarnation))
  let hyperionPerm := mkPrev (.preventAllButDamageToPermanent ⟨10⟩ 1)
  let hyperionPl := mkPrev (.preventAllButDamageToPlayer p0 1)
  let nonCommutingAll := #[panther, comeuppancePl, comeuppancePerm, nineLives, hyperionPerm, hyperionPl]
  let pureMatrixOk :=
    nonCommutingAll.all (fun pr =>
      !replacementPairCommutes pr mult &&
      !replacementPairCommutes mult pr &&
      !replacementPairCommutes pr add1 &&
      !replacementPairCommutes add1 pr &&
      !replacementPairCommutes pr plainPrev &&
      !replacementPairCommutes plainPrev pr) &&
    replacementPairCommutes plainPrev mult &&
    replacementPairCommutes mult plainPrev
  -- Live gameplay check: *Comeuppance* + damage doubler (`multiplyDamage`) pauses on `chooseReplacement p0`:
  let g0 := addPermanent g2Base balothA p1 p1
  let comId : ReplacementId := { kind := .preventDamageDealBack, object := none }
  let dblId : ReplacementId := { kind := .multiplyDamage, object := none }
  let g1 := g0.createEffect (.prevention {
      id := comId, source := none, controller := some p0, affectedPlayer := p0,
      kind := .preventDamageToPlayerWith p0 none true none }) (cause := some testCause)
  let g1 := g1.createEffect (.replacement {
      id := dblId, source := none, controller := some p1, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)
  let balothObj := (g1.permanentsOf p1)[0]!
  let gPaused := (g1.change (.pending .none)).dealDamageToPlayer p0 3
    (source := some balothObj) (cause := some testCause)
  let livePausedOk :=
    match gPaused.pending with
    | .chooseReplacement q cs => q == p0 && cs.contains comId && cs.contains dblId
    | _ => false
  -- Choosing `dblId` first doubles 3 -> 6, then Comeuppance prevents 6 and chains 6 deal-back
  -- to `balothA` (which the global doubler doubles to 12); SBAs then destroy `balothA`.
  let gAfter := mustApplyRaw gPaused p0 (.chooseReplacement dblId)
  let gAfterSba := gAfter.checkSBA
  let liveResolvedOk :=
    (gAfter.player p0).life == (g1.player p0).life &&
    (gAfter.permanentsOf p1).any (fun o => o.name == balothA.name && o.status.damage == 12) &&
    !(gAfterSba.permanentsOf p1).any (·.name == balothA.name)
  mustHold "p37_replacementPairCommutesPreventions" (pureMatrixOk && livePausedOk && liveResolvedOk) &&
  mustHold "p37_replacementPairCommutesPreventions.replay" (replayOk #[gPaused, gAfter, gAfterSba])

#guard
  -- 7. APNAP-ordered, pause-safe multi-player `.populate`:
  --    (a) Active player is `p1` (APNAP = `[p1, p2, p0]`). `p1` has 2 creature tokens and `p0` has 1.
  --        `p1` is prompted first (before `p0` populates); after `p1` picks, `p0` populates too.
  --    (b) Single-token populate for `p0` pauses on CR 616.1 ETB replacement before `p1` populates;
  --        after `p0` resolves the replacement choice, `p1` populates cleanly.
  let gA0 := addPermanent (addPermanent (addPermanent (withTurnOf g3Base p1) tokenBearA p1 p1) tokenBearB p1 p1) tokenBearA p0 p0
  let p1TokA := (gA0.permanentsOf p1).find? (·.name == tokenBearA.name) |>.get!.id
  let ctxA : InterpCtx := { controller := p0, oneShotEffectId := ⟨982⟩ }
  let popAll : Instruction := .create (.populate (.matching .anyPlayer .any))
  let gA1 := ((gA0.change (.pending .none)).runInstruction ctxA popAll).runUntilIdleOrPrompt 0
  let apnapFirstOk :=
    (match gA1.pending with
     | .resolutionChoice q (.chooseObjects { action := .createTokenCopy .., .. }) => q == p1
     | _ => false) &&
    (gA1.permanentsOf p0).size == 1
  let gA2 := mustApplyRaw gA1 p1 (.choosePermanents #[p1TokA])
  let apnapDoneOk :=
    (gA2.permanentsOf p1).size == 3 &&
    (gA2.permanentsOf p0).size == 2
  -- (b) Single-token CR 616.1 replacement pause:
  let shockTokenA : CardDef := {
    tokenBearA with
    staticAbilities := #[.replacement none (.entersTappedUnlessPay { items := #[.payLife (.const 2)] })]
  }
  let gB0 := addPermanent (addPermanent g2Base shockTokenA p0 p0) tokenBearB p1 p1
  let gB1 := ((gB0.change (.pending .none)).runInstruction ctxA popAll).runUntilIdleOrPrompt 0
  let declId? :=
    match gB1.pending with
    | .chooseReplacement q cs =>
      if q == p0 then cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.entersTappedDeclinePayLife) else none
    | _ => none
  let pauseFirstOk :=
    gB1.sbaPaused &&
    declId?.isSome &&
    (gB1.permanentsOf p1).size == 1
  let gB2 := mustApplyRaw gB1 p0 (.chooseReplacement declId?.get!)
  let pauseDoneOk :=
    !gB2.sbaPaused &&
    (gB2.permanentsOf p0).size == 2 &&
    (gB2.permanentsOf p1).size == 2
  mustHold "p37_populateApnapAndPauseSafe" (apnapFirstOk && apnapDoneOk && pauseFirstOk && pauseDoneOk) &&
  mustHold "p37_populateApnapAndPauseSafe.replay" (replayOk #[gA1, gA2, gB1, gB2])

#guard
  -- 8. Chained *Comeuppance* creature deal-back across a CR 616.1 replacement pause
  --    (both `Damage.dealDamageToPlayer` and `Combat.dealAssignedCombatDamageWith`):
  --    Two 4/4 attackers (`balothA`, `balothB`) of `p1` attack `p0` under *Comeuppance*, while
  --    `balothA` has a non-commuting damage-prevention pair (`preventDamagePutCounters` +
  --    `preventAllButDamageToPermanent`, both scoped strictly to `balothA`).
  --    Both deal-backs are queued via `WorkStep.dealDamageFrom`; `balothA`'s deal-back pauses on
  --    `Pending.chooseReplacement p1` without clobbering `balothB`'s deal-back, and after `p1`
  --    answers, `balothA` gets +1/+1 counters while `balothB` takes 4 lethal deal-back damage.
  let g0 := addPermanent (addPermanent g2Base balothA p1 p1) balothB p1 p1
  let gOppTurn := skipTo g0 .beginningOfCombat 120
  let gOppTurn :=
    if gOppTurn.activePlayer == p0 then skipTo (passBoth gOppTurn) .beginningOfCombat 120
    else gOppTurn
  let bA := (gOppTurn.permanentsOf p1).find? (·.name == balothA.name) |>.get!.id
  let bB := (gOppTurn.permanentsOf p1).find? (·.name == balothB.name) |>.get!.id
  let comId : ReplacementId := { kind := .preventDamageDealBack, object := none }
  let phId : ReplacementId := { kind := .preventDamagePutCounters, object := some bA }
  let hypId : ReplacementId := { kind := .preventAllButDamage, object := some bA }
  let g1 := gOppTurn.createEffect (.prevention {
      id := comId, source := none, controller := some p0, affectedPlayer := p0,
      kind := .preventDamageToPlayerWith p0 none true none }) (cause := some testCause)
  let g1 := g1.createEffect (.prevention {
      id := phId, source := some bA, controller := some p1, affectedPlayer := p1,
      kind := .preventDamagePutCounters bA .plusOnePlusOne }) (cause := some testCause)
  let g1 := g1.createEffect (.prevention {
      id := hypId, source := some bA, controller := some p1, affectedPlayer := p1,
      kind := .preventAllButDamageToPermanent bA 1 }) (cause := some testCause)
  -- (a) Noncombat `dealDamageToPlayer` creature deal-back chains `.dealDamageFrom`:
  let gNc0 := (g1.change (.pending .none)).dealDamageToPlayer p0 4
    (source := g1.findObject? bA) (cause := some testCause)
  let ncChainedOk :=
    gNc0.tasks.any fun
      | .work (.dealDamageFrom _ _ tid 4 ..) => tid == bA
      | _ => false
  let gNc1 := gNc0.runUntilIdleOrPrompt 0
  let ncPausedOk :=
    match gNc1.pending with
    | .chooseReplacement q cs => q == p1 && cs.contains phId && cs.contains hypId
    | _ => false
  let gNc2 := mustApplyRaw gNc1 p1 (.chooseReplacement phId)
  let ncDoneOk :=
    (gNc2.findObject? bA).any (fun o => o.isOnBattlefield && o.status.counterCount .plusOnePlusOne == 4)
  -- (b) Simultaneous combat damage (`dealAssignedCombatDamageWith`) with both `bA` and `bB`:
  let life0 := (g1.player p0).life
  let gC1 := passBoth g1
  let gC2 := mustApplyRaw gC1 p1 (.declareAttackers #[bA, bB])
  let gC3 := passBoth gC2
  let gC4 := mustApplyRaw gC3 p0 (.declareBlockers #[])
  let gCPaused := passBoth gC4
  let combatPausedOk :=
    (gCPaused.player p0).life == life0 &&
    (match gCPaused.pending with
     | .chooseReplacement q cs => q == p1 && cs.contains phId && cs.contains hypId
     | _ => false) &&
    (gCPaused.findObject? bB).any (·.isOnBattlefield)
  let gCRes := settle (mustApplyRaw gCPaused p1 (.chooseReplacement phId)) 20
  let combatDoneOk :=
    (gCRes.player p0).life == life0 &&
    (gCRes.findObject? bA).any (fun o => o.isOnBattlefield && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gCRes.permanentsOf p1).any (·.name == balothB.name)
  mustHold "p37_comeuppanceChainedDealBackAcrossPause"
    (ncChainedOk && ncPausedOk && ncDoneOk && combatPausedOk && combatDoneOk) &&
  mustHold "p37_comeuppanceChainedDealBackAcrossPause.replay"
    (replayOk #[gNc0, gNc1, gNc2, gCPaused, gCRes])

end Part37B

end Phase37RegressionsB

end Mtg.Engine.EventTests.Shard4
