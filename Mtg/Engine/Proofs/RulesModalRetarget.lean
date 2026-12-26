import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Interpreter.Stack

/-!
# CR 115.8 Modal Spell & Ability Retargeting Formal Proofs (`Mtg.Engine.Proofs.RulesModalRetarget`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 115.8**
from the 6 November 2026 Comprehensive Rules (`MagicCompRules 20261106.txt`):

> **115. Targets**
> **115.8.** Modal spells and abilities may have different targeting requirements
> for each mode. An effect that allows a player to change the target(s) of a
> modal spell or ability, or to choose new targets for a modal spell or ability,
> doesn’t allow that player to change its mode. (See rule 700.2.)

The suite is organized into six sections:

1. **Per-Mode Targeting Requirements for Modal Spells & Abilities
   (`Card/{Ability,ActivatedAbility,CardDef,Trigger}.lean`, `Game/SpellTargets.lean`,
   `Game/Triggers.lean`, CR 115.8 / 700.2)**:
   - Structural independence of `TargetSpec` across modes in `ModalSpec`,
     `CardDef.{modalSpec?,isModal,modes}`, `ActivatedAbility.{isModal,allModes}`,
     `TriggeredAbility.{modalSpec?,modeEffects,isModal}`, and `Game.triggerModesOf`.
   - Exact runtime `Game.resolveObjTargetSpec` / `Game.spellEffectOf` /
     `Game.currentSpellEffect` / `Game.targetSpecOf` selection showing that
     single-mode modal spells, modal activated abilities (`obj.abilityEffect`),
     and modal triggered abilities (`obj.triggeredAbility` + chosen
     `obj.abilityEffect`) each enforce the targeting specification of their
     chosen mode(s), and that `Game.modeIsChoosable` and `Game.legalTargetsForFace`
     evaluate each mode's targeting requirements independently.

2. **Event Reducer & `setStackEntryTargets` Mode-Preservation Invariants
   (`Game/Layers/ApplyChange.lean`, `Game/TriggerMatch/Batch.lean`,
   `Game/TriggerMatch/Tasks.lean`, `Game/Casting.lean`, `Game/SpellTargets.lean`,
   CR 115.8)**:
   - Unconditional `StackModesPreserved` invariant (preserving every stack slot's
     `objectId`, `chosenMode`, and `extraModes`, plus every object's `id`,
     `printed`, `owner`, `controller`, `zone`, `abilityEffect`,
     `triggeredAbility`, `isCopy`, `sourceId`, `chosenX`, `splicedEffects`, and
     object-index lookup view).
   - `applyCastTargetedEvent`, `applyCastEvent (.targeted ..)`,
     `applyRulesEvent (.cast (.targeted ..))`, `closeBatch`,
     `flushPendingPfeCheck`, `Game.record (GameEvent.targeted ..)`, and
     `Game.setStackEntryTargets` unconditionally preserve every stack entry's
     `chosenMode` and `extraModes`, every object's `abilityEffect` and
     `triggeredAbility`, `Game.chosenModeOf`, and `Game.chosenModesOf`, while
     updating only the targeted entry's `targets` (and preserving all other
     stack entries verbatim).

3. **Retargeting Helpers & Target Legality Enforcement
   (`Game/ModeledTriggers.lean`, `Game/ResolutionChoices/Common.lean`,
   `Game/SpellTargets.lean`, `Game/Trampoline.lean`, CR 115.8 / 115.7)**:
   - `Game.retargetAnswerToTarget?` maps `.mode idx` solely to
     `Target.player ⟨idx⟩` (never a mode change) and rejects unsupported answers.
   - `Game.commitStagedSpellTargets` and `Game.offerSpellRetarget` always
     preserve chosen modes and `abilityEffect` / `triggeredAbility`, updating
     targets only when `validTargetArrayForEntry` holds against the chosen
     mode's `targetSpecOf`.
   - `Game.advanceRetarget` and `Game.retargetStackObjectAtSlot` (across
     `.decline`, single-target `.objects`, bulk copy `.objects`, `.mode idx`,
     and all rejected answers; both `strictErrors = true` and `false`,
     `mustChange = true` and `false`) validate every candidate strictly against
     `g.targetSpecOf obj` of the already-chosen mode, reject or ignore targets
     that are illegal for the chosen mode (including `.mode idx` when the chosen
     mode does not target players), and never mutate `chosenMode`, `extraModes`,
     `abilityEffect`, or `triggeredAbility` (both unconditionally up to
     `finishResolutionChoice` and end-to-end through `finishResolutionChoice`
     on an after-SBA priority state).
   - `Game.canRetargetSpellToPermanent` checks `validTargetArrayForEntry` against
     the already-chosen mode's `targetSpecOf`, returning `false` when the
     permanent is illegal for the chosen mode.

4. **Player-Facing Action Boundary & Mode-Selection Lockout
   (`Game/CastSpell.lean`, `Game/ResolutionChoices.lean`, `Game/Actions.lean`,
   `Game/ResolutionChoices/Defaults.lean`, CR 115.8 / 601.2b / 700.2)**:
   - `Game.announceMode` unconditionally rejects when `g.pending` is `.none` or
     `.resolutionChoice q (.retargetStackObjects ..)`.
   - Through `Game.answerResolutionChoice`, `Game.applyActionFor`, and
     `Game.applyAction`, `Action.chooseMode idx` during `.retargetStackObjects`
     dispatches to `retargetStackObjectAtSlot ... (.mode idx)` (never
     `announceMode`), rejects when `idx ≥ g.players.size` or when the chosen
     mode cannot target that player under `strictErrors = true`, and never
     changes `chosenMode`, `extraModes`, `abilityEffect`, or `triggeredAbility`
     on any accepted action (`.choosePermanents`, `.chooseMode`, `.decline`).
   - `Game.defaultChoiceAction` for optional `.retargetStackObjects` returns
     `.decline` (never switches modes).

5. **Interpreter `chooseNewTargets` & Copy-with-New-Targets Preservation
   (`Game/Interpreter/Stack.lean`, `Game/ResolutionEffects.lean`,
   `Game/State/ZoneReducers.lean`, CR 115.8 / 707.10)**:
   - `Game.execStackWithConts` and `Game.execStack` for
     `StackOp.chooseNewTargets objsExpr optional none` (single-target,
     multi-target, and untargeted-mode no-op) and
     `StackOp.chooseNewTargets objsExpr optional (some ftExpr)` (optional
     `.chooseBool` prompt, mandatory fixed-permanent redirect via
     `canRetargetSpellToPermanent` + `setStackEntryTargets`, and no-op when the
     fixed permanent is illegal for the already-chosen mode).
   - `Game.applyStackObjectEvent (.copied ..)`, `Game.copyStackSpellWithId`,
     `Game.copySingleStackOrCard`, and `Game.execStack` for
     `StackOp.copyStackObject` (`chooseOne := true`, `copies := 1`,
     `mayNewTargets := true`) preserve the original modal spell or ability's
     `chosenMode`, `extraModes`, `abilityEffect`, and `triggeredAbility` onto
     the copy before opening `.retargetStackObjects`.

6. **Concrete End-to-End Non-Vacuity Witnesses (CR 115.8 / 700.2)** (Section 6).
-/

namespace Mtg.Engine

/-! ## Section 1: Per-Mode Targeting Requirements for Modal Spells & Abilities -/

section ModalAstAndSpecs

/-- CR 115.8: A `CardDef` whose `spellEffect` is `.chooseModes ms` (with
`chooseAtResolution = false`) is modal. -/
theorem CardDef.isModal_of_chooseModes (c : CardDef) (ms : ModalSpec)
    (heff : c.spellEffect = some { body := .chooseModes ms })
    (hres : ms.chooseAtResolution = false) :
    c.isModal = true := by
  unfold CardDef.isModal CardDef.modalSpec?
  simp [heff, Effect.modalSpec?, Instruction.modalSpec?, hres]

/-- CR 115.8: A modal `CardDef` exposes every mode from its `ModalSpec` verbatim. -/
theorem CardDef.modes_of_chooseModes (c : CardDef) (ms : ModalSpec)
    (heff : c.spellEffect = some { body := .chooseModes ms }) :
    c.modes = ms.modes := by
  unfold CardDef.modes CardDef.modalSpec?
  simp [heff, Effect.modalSpec?, Instruction.modalSpec?]

/-- CR 115.8: An `ActivatedAbility` with a `ModalSpec` of at least two modes
(chosen on activation) is modal. -/
theorem ActivatedAbility.isModal_of_chooseModes (ab : ActivatedAbility) (ms : ModalSpec)
    (heff : ab.effect = { body := .chooseModes ms })
    (hsz : 2 ≤ ms.modes.size)
    (hres : ms.chooseAtResolution = false) :
    ab.isModal = true := by
  unfold ActivatedAbility.isModal ActivatedAbility.modalSpec?
  simp [heff, Effect.modalSpec?, Instruction.modalSpec?, hsz, hres]

/-- CR 115.8: A modal `ActivatedAbility` exposes every mode from its `ModalSpec`. -/
theorem ActivatedAbility.allModes_of_chooseModes (ab : ActivatedAbility) (ms : ModalSpec)
    (heff : ab.effect = { body := .chooseModes ms })
    (hne : ms.modes.isEmpty = false) :
    ab.allModes = ms.modes := by
  unfold ActivatedAbility.allModes ActivatedAbility.modalSpec?
  simp [heff, Effect.modalSpec?, Instruction.modalSpec?, hne]

/-- CR 115.8: A `TriggeredAbility` with `.chooseModes ms` exposes `ms.modes` via
`modeEffects` and is modal whenever `ms.modes` is non-empty. -/
theorem TriggeredAbility.modeEffects_of_chooseModes (ab : TriggeredAbility) (ms : ModalSpec)
    (heff : ab.effect = { body := .chooseModes ms }) :
    ab.modeEffects = ms.modes := by
  unfold TriggeredAbility.modeEffects TriggeredAbility.modalSpec?
  simp [heff, Effect.modalSpec?, Instruction.modalSpec?]

theorem TriggeredAbility.isModal_of_chooseModes (ab : TriggeredAbility) (ms : ModalSpec)
    (heff : ab.effect = { body := .chooseModes ms })
    (hne : ms.modes.isEmpty = false) :
    ab.isModal = true := by
  unfold TriggeredAbility.isModal
  rw [TriggeredAbility.modeEffects_of_chooseModes ab ms heff, hne]
  rfl

end ModalAstAndSpecs

namespace Game

/-- Helper predicate: a `TargetSpec` has static slots without dynamic `forEach?`,
`xBound?`, target-free `onlyIf?`, or non-constant `division?`. -/
def StaticTargetSpec (spec : TargetSpec) : Prop :=
  ∀ sl ∈ spec.slots.toList,
    sl.forEach? = none ∧
    sl.xBound? = none ∧
    sl.onlyIf?.any (!·.mentionsTarget) = false ∧
    (sl.division? = none ∨ ∃ k n, sl.division? = some (k, .const n))

private theorem array_any_eq_false_of_toList {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs.toList, p x = false) : xs.any p = false := by
  rw [← Array.any_toList, List.any_eq_false]
  intro x hx
  simp [h x hx]

/-- CR 115.8: `pruneInactiveOnlyIfSpec` is the identity when no slot has a
target-free `onlyIf?` guard. -/
theorem pruneInactiveOnlyIfSpec_of_no_onlyIf (g : Game) (caster : PlayerId)
    (spec : TargetSpec) (sourceId stackSelfId : Option ObjectId)
    (chosenXOverride : Option Nat)
    (hno : spec.slots.any (fun s => s.onlyIf?.any (!·.mentionsTarget)) = false) :
    g.pruneInactiveOnlyIfSpec caster spec sourceId stackSelfId chosenXOverride = spec := by
  unfold pruneInactiveOnlyIfSpec
  simp only [hno, Bool.not_false, ↓reduceIte]

/-- CR 115.8: For a static `TargetSpec` on an object without `chosenX`,
`resolveObjTargetSpec` returns the mode's `TargetSpec` unchanged. -/
theorem resolveObjTargetSpec_of_static (g : Game) (obj : GameObject) (spec : TargetSpec)
    (hstat : StaticTargetSpec spec)
    (hnoX : (obj.chosenX.orElse (fun _ => g.chosenXOf? obj.id)).orElse
      (fun _ => obj.sourceId.bind (fun sid =>
        (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))) = none) :
    g.resolveObjTargetSpec obj spec = spec := by
  have hfe : spec.slots.any (fun s => s.forEach?.isSome || s.xBound?.isSome) = false :=
    array_any_eq_false_of_toList spec.slots _ fun sl hsl => by
      have ⟨h1, h2, _, _⟩ := hstat sl hsl
      simp [h1, h2]
  have hoi : spec.slots.any (fun s => s.onlyIf?.any (!·.mentionsTarget)) = false :=
    array_any_eq_false_of_toList spec.slots _ fun sl hsl => (hstat sl hsl).2.2.1
  delta resolveObjTargetSpec
  extract_lets ctrl stackId srcId spec1 spec1' chosenX? spec2 env_unused materializeDiv
  have hspec1 : spec1 = spec := by
    dsimp only [spec1]
    rw [hfe]
    rfl
  have hspec1' : spec1' = spec := by
    dsimp only [spec1']
    rw [hspec1]
    exact pruneInactiveOnlyIfSpec_of_no_onlyIf g ctrl spec srcId stackId none hoi
  have hspec2 : spec2 = spec := by
    dsimp only [spec2, chosenX?]
    rw [hnoX]
    exact hspec1'
  rw [hspec2]
  split
  · rename_i hany
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨sl, hsl, hbad⟩
    rcases (hstat sl hsl).2.2.2 with hnone | ⟨k, n, hconst⟩
    · rw [hnone] at hbad; cases hbad
    · rw [hconst] at hbad; cases hbad
  · rfl

/-- CR 115.8: For a modal spell with `chosenMode = none`, `spellEffectOf` yields `none`. -/
theorem spellEffectOf_modal_none (g : Game) (o : GameObject)
    (hmodal : (g.baseCard o).isModal = true) :
    g.spellEffectOf o none = none := by
  unfold spellEffectOf
  simp [hmodal]

/-- CR 115.8: For a single-mode modal spell (`chosenMode = some i`, `extra = #[]`)
without Layer-3 text changes, `eachOpponent` target expansion, or `chosenX`,
`spellEffectOf` returns the `i`-th mode's `Effect` directly. -/
theorem spellEffectOf_modal_single (g : Game) (o : GameObject) (i : Nat) (m : Effect)
    (hmodal : (g.baseCard o).isModal = true)
    (hmode : (g.baseCard o).modes[i]? = some m)
    (htcs : g.evalLayer3 o = #[])
    (hnoX : (if o.zone == .stack then o.chosenX.orElse (fun _ => g.chosenXOf? o.id) else none) = none)
    (hexp : ∀ p sid src, g.expandEachOpponentEffect p m sid (sourceId := src) = m) :
    g.spellEffectOf o (some i) #[] false false false = some m := by
  unfold spellEffectOf
  have hctx : applyCastContextTargetMods m false false false = m := by
    unfold applyCastContextTargetMods; rfl
  simp only [hmodal, ↓reduceIte, Array.isEmpty_empty, hmode, Option.map_some, hctx, htcs, hnoX]
  rw [hexp]

/-- CR 115.8: On the stack, `currentSpellEffect` of a modal spell resolves strictly
through the `chosenMode` and `extraModes` stored on its `StackEntry`. -/
theorem currentSpellEffect_of_stackEntry (g : Game) (o : GameObject) (e : StackEntry)
    (hse : g.stack.find? (fun s => s.objectId == o.id) = some e)
    (hkick : g.wasKicked o.id = false)
    (hgift : ((g.giftPromisedTo? o.id).isSome ||
      g.proposedSpell.any (fun p => p.spellId == o.id && p.giftTo.isSome)) = false)
    (hbarg : (g.wasBargained o.id ||
      g.proposedSpell.any (fun p => p.spellId == o.id && p.bargained)) = false) :
    g.currentSpellEffect o = g.spellEffectOf o e.chosenMode e.extraModes false false false := by
  unfold currentSpellEffect
  simp [hse, hkick, hgift, hbarg]

/-- CR 115.8: A modal spell on the stack with `chosenMode = some i` (`extraModes = #[]`)
gets its `targetSpecOf` strictly from mode `i`'s `TargetSpec`. -/
theorem targetSpecOf_modal_spell_single (g : Game) (o : GameObject) (e : StackEntry)
    (i : Nat) (m : Effect)
    (hab : o.abilityEffect = none)
    (htrig : o.triggeredAbility = none)
    (hsplice : o.splicedEffects = #[])
    (hprop : g.proposedSpell.all (fun pr => pr.spellId != o.id) = true)
    (hse : g.stack.find? (fun s => s.objectId == o.id) = some e)
    (hcm : e.chosenMode = some i)
    (hextra : e.extraModes = #[])
    (hmodal : (g.baseCard o).isModal = true)
    (hmode : (g.baseCard o).modes[i]? = some m)
    (htcs : g.evalLayer3 o = #[])
    (hkick : g.wasKicked o.id = false)
    (hgift : ((g.giftPromisedTo? o.id).isSome ||
      g.proposedSpell.any (fun p => p.spellId == o.id && p.giftTo.isSome)) = false)
    (hbarg : (g.wasBargained o.id ||
      g.proposedSpell.any (fun p => p.spellId == o.id && p.bargained)) = false)
    (hnoX : (if o.zone == .stack then o.chosenX.orElse (fun _ => g.chosenXOf? o.id) else none) = none)
    (hnoX2 : (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).orElse
      (fun _ => o.sourceId.bind (fun sid =>
        (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))) = none)
    (hexp : ∀ p sid src, g.expandEachOpponentEffect p m sid (sourceId := src) = m)
    (hstat : StaticTargetSpec m.targets) :
    g.targetSpecOf o = m.targets := by
  have hcur : g.currentSpellEffect o = some m := by
    rw [currentSpellEffect_of_stackEntry g o e hse hkick hgift hbarg, hcm, hextra]
    exact spellEffectOf_modal_single g o i m hmodal hmode htcs hnoX hexp
  unfold targetSpecOf
  simp only [hab, htrig, hcur, hsplice, Array.isEmpty_empty, ↓reduceIte]
  cases hps : g.proposedSpell with
  | none =>
    exact resolveObjTargetSpec_of_static g o m.targets hstat hnoX2
  | some prop =>
    rw [hps] at hprop
    have hne : (prop.spellId == o.id) = false := by
      simpa [Option.all, bne] using hprop
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact resolveObjTargetSpec_of_static g o m.targets hstat hnoX2

/-- CR 115.8: For a modal spell with two modes `m0` (at index `i`) and `m1` (at
index `j`) carrying distinct static `TargetSpec`s, choosing `e0.chosenMode = some i`
in `g0` versus `e1.chosenMode = some j` in `g1` yields `g0.targetSpecOf o = m0.targets`,
`g1.targetSpecOf o = m1.targets`, and `g0.targetSpecOf o ≠ g1.targetSpecOf o`. -/
theorem targetSpecOf_modal_spell_diff_modes (g0 g1 : Game) (o : GameObject)
    (e0 e1 : StackEntry) (i j : Nat) (m0 m1 : Effect)
    (hab : o.abilityEffect = none)
    (htrig : o.triggeredAbility = none)
    (hsplice : o.splicedEffects = #[])
    (hprop0 : g0.proposedSpell.all (fun pr => pr.spellId != o.id) = true)
    (hprop1 : g1.proposedSpell.all (fun pr => pr.spellId != o.id) = true)
    (hse0 : g0.stack.find? (fun s => s.objectId == o.id) = some e0)
    (hse1 : g1.stack.find? (fun s => s.objectId == o.id) = some e1)
    (hcm0 : e0.chosenMode = some i)
    (hcm1 : e1.chosenMode = some j)
    (hextra0 : e0.extraModes = #[])
    (hextra1 : e1.extraModes = #[])
    (hmodal0 : (g0.baseCard o).isModal = true)
    (hmodal1 : (g1.baseCard o).isModal = true)
    (hmode0 : (g0.baseCard o).modes[i]? = some m0)
    (hmode1 : (g1.baseCard o).modes[j]? = some m1)
    (htcs0 : g0.evalLayer3 o = #[])
    (htcs1 : g1.evalLayer3 o = #[])
    (hkick0 : g0.wasKicked o.id = false)
    (hkick1 : g1.wasKicked o.id = false)
    (hgift0 : ((g0.giftPromisedTo? o.id).isSome ||
      g0.proposedSpell.any (fun p => p.spellId == o.id && p.giftTo.isSome)) = false)
    (hgift1 : ((g1.giftPromisedTo? o.id).isSome ||
      g1.proposedSpell.any (fun p => p.spellId == o.id && p.giftTo.isSome)) = false)
    (hbarg0 : (g0.wasBargained o.id ||
      g0.proposedSpell.any (fun p => p.spellId == o.id && p.bargained)) = false)
    (hbarg1 : (g1.wasBargained o.id ||
      g1.proposedSpell.any (fun p => p.spellId == o.id && p.bargained)) = false)
    (hnoX0 : (if o.zone == .stack then o.chosenX.orElse (fun _ => g0.chosenXOf? o.id) else none) = none)
    (hnoX1 : (if o.zone == .stack then o.chosenX.orElse (fun _ => g1.chosenXOf? o.id) else none) = none)
    (hnoX2_0 : (o.chosenX.orElse (fun _ => g0.chosenXOf? o.id)).orElse
      (fun _ => o.sourceId.bind (fun sid =>
        (g0.monstrosityXOf? sid).orElse (fun _ => g0.chosenXOf? sid))) = none)
    (hnoX2_1 : (o.chosenX.orElse (fun _ => g1.chosenXOf? o.id)).orElse
      (fun _ => o.sourceId.bind (fun sid =>
        (g1.monstrosityXOf? sid).orElse (fun _ => g1.chosenXOf? sid))) = none)
    (hexp0 : ∀ p sid src, g0.expandEachOpponentEffect p m0 sid (sourceId := src) = m0)
    (hexp1 : ∀ p sid src, g1.expandEachOpponentEffect p m1 sid (sourceId := src) = m1)
    (hstat0 : StaticTargetSpec m0.targets)
    (hstat1 : StaticTargetSpec m1.targets)
    (hne : m0.targets ≠ m1.targets) :
    g0.targetSpecOf o = m0.targets ∧
    g1.targetSpecOf o = m1.targets ∧
    g0.targetSpecOf o ≠ g1.targetSpecOf o := by
  have ht0 : g0.targetSpecOf o = m0.targets :=
    targetSpecOf_modal_spell_single g0 o e0 i m0 hab htrig hsplice hprop0 hse0 hcm0 hextra0
      hmodal0 hmode0 htcs0 hkick0 hgift0 hbarg0 hnoX0 hnoX2_0 hexp0 hstat0
  have ht1 : g1.targetSpecOf o = m1.targets :=
    targetSpecOf_modal_spell_single g1 o e1 j m1 hab htrig hsplice hprop1 hse1 hcm1 hextra1
      hmodal1 hmode1 htcs1 hkick1 hgift1 hbarg1 hnoX1 hnoX2_1 hexp1 hstat1
  exact ⟨ht0, ht1, by rw [ht0, ht1]; exact hne⟩

/-- CR 115.8: For a modal activated or triggered ability on the stack whose chosen
mode(s) have been committed to `obj.abilityEffect = some chosen`, `targetSpecOf`
reads strictly `chosen.targets` (independent of any unchosen mode). -/
theorem targetSpecOf_abilityEffect (g : Game) (o : GameObject) (chosen : Effect)
    (hab : o.abilityEffect = some chosen)
    (hprop : g.proposedSpell.all (fun pr => pr.spellId != o.id) = true)
    (hstat : StaticTargetSpec chosen.targets)
    (hnoX : (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).orElse
      (fun _ => o.sourceId.bind (fun sid =>
        (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))) = none) :
    g.targetSpecOf o = chosen.targets := by
  unfold targetSpecOf
  simp only [hab]
  cases hps : g.proposedSpell with
  | none =>
    exact resolveObjTargetSpec_of_static g o chosen.targets hstat hnoX
  | some prop =>
    rw [hps] at hprop
    have hne : (prop.spellId == o.id) = false := by
      simpa [Option.all, bne] using hprop
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact resolveObjTargetSpec_of_static g o chosen.targets hstat hnoX

/-- CR 115.8: `triggerModesOf` exposes every mode of a modal triggered ability
when `obj.abilityEffect` is not itself a nested `.chooseModes` and
`obj.triggeredAbility = some ab`. -/
theorem triggerModesOf_triggeredAbility (g : Game) (obj : GameObject) (ab : TriggeredAbility)
    (hnoAbModal : obj.abilityEffect.bind (·.modalSpec?) = none)
    (htrig : obj.triggeredAbility = some ab) :
    g.triggerModesOf obj = ab.modeEffects := by
  unfold triggerModesOf
  simp [hnoAbModal, htrig]

/-- CR 115.8: A mode that requires no target (`requiresTarget = false`) is always
choosable under `modeIsChoosable`, even when no targets exist for other modes. -/
theorem modeIsChoosable_no_target (g : Game) (p : PlayerId) (e : Effect)
    (sourceId stackSelfId : Option ObjectId) (allowFreeX : Bool)
    (hexp : g.expandEachOpponentEffect p e stackSelfId (sourceId := sourceId) = e)
    (hnoReq : e.requiresTarget = false) :
    g.modeIsChoosable p e sourceId stackSelfId allowFreeX = true := by
  unfold modeIsChoosable
  simp [hexp, hnoReq]

/-- CR 115.8: `legalTargetsForFace` with `chosenMode = some i` consults strictly
mode `i` rather than unioning other modes' target requirements. -/
theorem legalTargetsForFace_modal_single (g : Game) (p : PlayerId) (c : CardDef)
    (i : Nat) (m : Effect) (sourceId : Option ObjectId)
    (hmodal : c.isModal = true)
    (hmode : c.modes[i]? = some m)
    (hexp : g.expandEachOpponentEffect p m (sourceId := sourceId) = m) :
    g.legalTargetsForFace p c (some i) #[] sourceId = g.legalTargets p m sourceId := by
  unfold legalTargetsForFace
  simp [hmodal, hmode, hexp]

/-! ## Section 2: Event Reducer & `setStackEntryTargets` Mode-Preservation Invariants -/

/-- Projection of the modal-relevant fields of a `GameObject` that retargeting,
batch closing, and `applyChange` post-processing must never alter (CR 115.8). -/
structure ObjModalView where
  id : ObjectId
  printed : CardDef
  owner : PlayerId
  controller : Option PlayerId
  zone : Zone
  abilityEffect : Option Effect
  triggeredAbility : Option TriggeredAbility
  isCopy : Bool
  sourceId : Option ObjectId
  chosenX : Option Nat
  splicedEffects : Array Effect

def objModalView (o : GameObject) : ObjModalView :=
  { id := o.id
    printed := o.printed
    owner := o.owner
    controller := o.controller
    zone := o.zone
    abilityEffect := o.abilityEffect
    triggeredAbility := o.triggeredAbility
    isCopy := o.isCopy
    sourceId := o.sourceId
    chosenX := o.chosenX
    splicedEffects := o.splicedEffects }

/-- Object-lookup projection of `StateIndex` preserved across event recording
(`pushEvent`) and all non-structural `Game` updates. -/
structure ObjIndexView where
  objCount : Nat
  objSlots : Array Nat
  objOverflow : Std.HashMap ObjectId Nat

def objIndexView (ix : StateIndex) : ObjIndexView :=
  { objCount := ix.objCount
    objSlots := ix.objSlots
    objOverflow := ix.objOverflow }

private theorem pushEvent_objIndexView (g : Game) (e : GameEvent) :
    objIndexView (g.pushEvent e).stateIndex = objIndexView g.stateIndex := by
  have hobj : (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
      (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
      (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
    unfold pushEvent
    dsimp only
    split
    · exact StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
  unfold objIndexView
  rw [hobj.1, hobj.2.1, hobj.2.2]

/-- Full stack-mode and modal-object preservation invariant between `g1` and `g2`:
every stack slot retains its `objectId`, `chosenMode`, and `extraModes`, and
every `GameObject` slot (along with the object-lookup index view) retains all
modal fields via `objModalView`. -/
structure StackModesPreserved (g1 g2 : Game) : Prop where
  stack_size : g1.stack.size = g2.stack.size
  stack_slot : ∀ (i : Nat) (hi : i < g1.stack.size),
    let e1 := g1.stack[i]'hi
    let e2 := g2.stack[i]'(by rw [← stack_size]; exact hi)
    e1.objectId = e2.objectId ∧ e1.chosenMode = e2.chosenMode ∧ e1.extraModes = e2.extraModes
  objects_view : g1.objects.map objModalView = g2.objects.map objModalView
  objIndex_eq : objIndexView g1.stateIndex = objIndexView g2.stateIndex

theorem StackModesPreserved.refl (g : Game) : StackModesPreserved g g where
  stack_size := rfl
  stack_slot _ _ := ⟨rfl, rfl, rfl⟩
  objects_view := rfl
  objIndex_eq := rfl

theorem StackModesPreserved.trans {g1 g2 g3 : Game}
    (h12 : StackModesPreserved g1 g2) (h23 : StackModesPreserved g2 g3) :
    StackModesPreserved g1 g3 where
  stack_size := h12.stack_size.trans h23.stack_size
  stack_slot i hi := by
    have h1 := h12.stack_slot i hi
    have hi2 : i < g2.stack.size := by rw [← h12.stack_size]; exact hi
    have h2 := h23.stack_slot i hi2
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  objects_view := h12.objects_view.trans h23.objects_view
  objIndex_eq := h12.objIndex_eq.trans h23.objIndex_eq

theorem StackModesPreserved.of_fields {g1 g2 : Game}
    (hstk : g1.stack = g2.stack)
    (hobj : g1.objects.map objModalView = g2.objects.map objModalView)
    (hix : objIndexView g1.stateIndex = objIndexView g2.stateIndex) :
    StackModesPreserved g1 g2 where
  stack_size := by rw [hstk]
  stack_slot i hi := by
    have heq : g1.stack[i]'hi = g2.stack[i]'(by rw [← hstk]; exact hi) := by
      simp [hstk]
    rw [heq]
    exact ⟨rfl, rfl, rfl⟩
  objects_view := hobj
  objIndex_eq := hix

private theorem objects_size_of_view_eq {g1 g2 : Game}
    (h : g1.objects.map objModalView = g2.objects.map objModalView) :
    g1.objects.size = g2.objects.size := by
  have hs := congrArg Array.size h
  simpa [Array.size_map] using hs

private theorem objects_view_getElem {g1 g2 : Game}
    (h : g1.objects.map objModalView = g2.objects.map objModalView)
    (i : Nat) (hi1 : i < g1.objects.size) (hi2 : i < g2.objects.size) :
    objModalView (g1.objects[i]'hi1) = objModalView (g2.objects[i]'hi2) := by
  have hm1 : i < (g1.objects.map objModalView).size := by simpa [Array.size_map] using hi1
  have hm2 : i < (g2.objects.map objModalView).size := by simpa [Array.size_map] using hi2
  have hget : (g1.objects.map objModalView)[i]'hm1 = (g2.objects.map objModalView)[i]'hm2 := by
    simp [h]
  simpa [Array.getElem_map] using hget

private theorem list_find?_map_modes {α β : Type} (p1 p2 : α → Bool)
    (xs ys : List α) (hsz : xs.length = ys.length)
    (helem : ∀ (i : Nat) (hi : i < xs.length),
      p1 (xs[i]'hi) = p2 (ys[i]'(by omega)))
    (f : α → β)
    (hf : ∀ (i : Nat) (hi : i < xs.length),
      f (xs[i]'hi) = f (ys[i]'(by omega))) :
    (xs.find? p1).map f = (ys.find? p2).map f := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hsz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hsz
    | cons y ys =>
      have hp0 : p1 x = p2 y := helem 0 (by simp)
      have hf0 : f x = f y := hf 0 (by simp)
      simp only [List.find?_cons, hp0]
      cases p2 y with
      | true => simp [hf0]
      | false =>
        apply ih ys (by simpa using hsz)
        · intro i hi
          exact helem (i + 1) (by simpa using Nat.succ_lt_succ hi)
        · intro i hi
          exact hf (i + 1) (by simpa using Nat.succ_lt_succ hi)

/-- CR 115.8: `StackModesPreserved` implies `stackEntry?` preserves `chosenMode`
and `extraModes` for every stack object ID. -/
theorem StackModesPreserved.stackEntry?_modes {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (oid : ObjectId) :
    (g1.stackEntry? oid).map (fun e => (e.chosenMode, e.extraModes)) =
      (g2.stackEntry? oid).map (fun e => (e.chosenMode, e.extraModes)) := by
  unfold stackEntry?
  rw [← Array.find?_toList, ← Array.find?_toList]
  refine list_find?_map_modes
    (fun e => e.objectId == oid) (fun e => e.objectId == oid)
    g1.stack.toList g2.stack.toList
    (by simpa using h.stack_size)
    (fun i hi => by
      have hslot := h.stack_slot i (by simpa using hi)
      simp [hslot.1])
    (fun e => (e.chosenMode, e.extraModes))
    (fun i hi => by
      have hslot := h.stack_slot i (by simpa using hi)
      simp [hslot.2.1, hslot.2.2])

theorem StackModesPreserved.chosenModeOf {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (o : GameObject) :
    g1.chosenModeOf o = g2.chosenModeOf o := by
  unfold Game.chosenModeOf
  have hm := h.stackEntry?_modes o.id
  unfold stackEntry? at hm
  cases h1 : g1.stack.find? (fun e => e.objectId == o.id) with
  | none =>
    rw [h1] at hm
    cases h2 : g2.stack.find? (fun e => e.objectId == o.id) with
    | none => rfl
    | some e2 => rw [h2] at hm; simp at hm
  | some e1 =>
    rw [h1] at hm
    cases h2 : g2.stack.find? (fun e => e.objectId == o.id) with
    | none => rw [h2] at hm; simp at hm
    | some e2 =>
      rw [h2] at hm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      exact hm.1

theorem StackModesPreserved.chosenModesOf {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (o : GameObject) :
    g1.chosenModesOf o = g2.chosenModesOf o := by
  unfold Game.chosenModesOf
  have hm := h.stackEntry?_modes o.id
  unfold stackEntry? at hm
  cases h1 : g1.stack.find? (fun e => e.objectId == o.id) with
  | none =>
    rw [h1] at hm
    cases h2 : g2.stack.find? (fun e => e.objectId == o.id) with
    | none => rfl
    | some e2 => rw [h2] at hm; simp at hm
  | some e1 =>
    rw [h1] at hm
    cases h2 : g2.stack.find? (fun e => e.objectId == o.id) with
    | none => rw [h2] at hm; simp at hm
    | some e2 =>
      rw [h2] at hm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      dsimp only
      rw [hm.1, hm.2]

theorem StackModesPreserved.findObjectIdx? {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (id : ObjectId) :
    g1.findObjectIdx? id = g2.findObjectIdx? id := by
  have hsz := objects_size_of_view_eq h.objects_view
  exact Game.findObjectIdx?_eq_of_sameObjIds hsz
    (fun k hk =>
      congrArg ObjModalView.id (objects_view_getElem h.objects_view k hk (hsz ▸ hk)))
    (congrArg ObjIndexView.objCount h.objIndex_eq)
    (congrArg ObjIndexView.objSlots h.objIndex_eq)
    (congrArg ObjIndexView.objOverflow h.objIndex_eq)
    id

/-- CR 115.8: `StackModesPreserved` implies `findObject?` preserves every object's
`objModalView` (hence `abilityEffect`, `triggeredAbility`, `printed`, `zone`, etc.). -/
theorem StackModesPreserved.findObject?_view {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (id : ObjectId) :
    (g1.findObject? id).map objModalView = (g2.findObject? id).map objModalView := by
  have hsz := objects_size_of_view_eq h.objects_view
  unfold findObject?
  rw [h.findObjectIdx? id]
  cases hidx : g2.findObjectIdx? id with
  | none => rfl
  | some idx =>
    by_cases hlt : idx < g2.objects.size
    · have hlt1 : idx < g1.objects.size := by omega
      have hg1 : g1.objects[idx]? = some (g1.objects[idx]'hlt1) := Array.getElem?_eq_getElem hlt1
      have hg2 : g2.objects[idx]? = some (g2.objects[idx]'hlt) := Array.getElem?_eq_getElem hlt
      simp only [hg1, hg2, Option.map_some, objects_view_getElem h.objects_view idx hlt1 hlt]
    · have hlt1 : ¬ idx < g1.objects.size := by omega
      have hg1 : g1.objects[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt1)
      have hg2 : g2.objects[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
      simp only [hg1, hg2]

theorem StackModesPreserved.findObject?_abilityEffect {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (id : ObjectId) :
    (g1.findObject? id).map (·.abilityEffect) = (g2.findObject? id).map (·.abilityEffect) := by
  have hv := congrArg (Option.map ObjModalView.abilityEffect) (h.findObject?_view id)
  simpa [Option.map_map, Function.comp_def, objModalView] using hv

theorem StackModesPreserved.findObject?_triggeredAbility {g1 g2 : Game}
    (h : StackModesPreserved g1 g2) (id : ObjectId) :
    (g1.findObject? id).map (·.triggeredAbility) = (g2.findObject? id).map (·.triggeredAbility) := by
  have hv := congrArg (Option.map ObjModalView.triggeredAbility) (h.findObject?_view id)
  simpa [Option.map_map, Function.comp_def, objModalView] using hv

/-- CR 115.8: `applyCastTargetedEvent` updates only targets / division / skipped
slots on the targeted stack entry and unconditionally preserves `StackModesPreserved`. -/
theorem applyCastTargetedEvent_preserves_modes (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) :
    StackModesPreserved g (g.applyCastTargetedEvent oid targets division skipped) := by
  unfold applyCastTargetedEvent
  dsimp only
  split
  · refine
      { stack_size := by simp
        stack_slot := fun k hk => by
          simp only [Array.getElem_set]
          split
          · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
        objects_view := rfl
        objIndex_eq := rfl }
  · exact StackModesPreserved.refl g

theorem applyCastTargetedEvent_stack_size (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) :
    (g.applyCastTargetedEvent oid targets division skipped).stack.size = g.stack.size :=
  (applyCastTargetedEvent_preserves_modes g oid targets division skipped).stack_size.symm

/-- Exact post-state of `applyCastTargetedEvent`: the targeted stack slot gets the
new `targets` and `division` while retaining its exact `chosenMode` and `extraModes`. -/
theorem applyCastTargetedEvent_stack_getElem (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat)
    (i : Nat) (h : g.stack.findIdx? (·.objectId == oid) = some i) :
    have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    let g' := g.applyCastTargetedEvent oid targets division skipped
    have hi' : i < g'.stack.size := by
      rw [applyCastTargetedEvent_stack_size]; exact hi
    let se := g.stack[i]'hi
    let se' := g'.stack[i]'hi'
    se'.objectId = se.objectId ∧
    se'.controller = se.controller ∧
    se'.targets = targets ∧
    se'.dividedDamage = division ∧
    se'.chosenMode = se.chosenMode ∧
    se'.extraModes = se.extraModes ∧
    se'.targetsAnnounced = true := by
  have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
  have hstk : (g.applyCastTargetedEvent oid targets division skipped).stack =
      g.stack.set i
        { g.stack[i]'hi with
          targets := targets
          dividedDamage := division
          skippedOptionalSlots :=
            if skipped.isEmpty then (g.stack[i]'hi).skippedOptionalSlots else skipped
          targetsAnnounced := true } hi := by
    unfold applyCastTargetedEvent
    dsimp only
    split
    · rename_i j hj
      have hij : j = i := Option.some.inj (hj.symm.trans h)
      subst hij
      rfl
    · rename_i hnone
      rw [h] at hnone; cases hnone
  dsimp only
  simp only [hstk, Array.getElem_set_self, and_self]

/-- Every stack entry at an index other than the targeted one is untouched by
`applyCastTargetedEvent`. -/
theorem applyCastTargetedEvent_stack_other (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat)
    (i j : Nat) (h : g.stack.findIdx? (·.objectId == oid) = some i)
    (hj : j < g.stack.size) (hne : i ≠ j) :
    let g' := g.applyCastTargetedEvent oid targets division skipped
    g'.stack[j]'(by rw [applyCastTargetedEvent_stack_size]; exact hj) = g.stack[j]'hj := by
  have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
  have hstk : (g.applyCastTargetedEvent oid targets division skipped).stack =
      g.stack.set i
        { g.stack[i]'hi with
          targets := targets
          dividedDamage := division
          skippedOptionalSlots :=
            if skipped.isEmpty then (g.stack[i]'hi).skippedOptionalSlots else skipped
          targetsAnnounced := true } hi := by
    unfold applyCastTargetedEvent
    dsimp only
    split
    · rename_i k hk
      have hki : k = i := Option.some.inj (hk.symm.trans h)
      subst hki
      rfl
    · rename_i hnone
      rw [h] at hnone; cases hnone
  dsimp only
  simp only [hstk, Array.getElem_set_ne hi hj hne]

theorem applyCastEvent_targeted_preserves_modes (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) (evIdx? : Option Nat) :
    StackModesPreserved g (g.applyCastEvent (.targeted oid targets division skipped) evIdx?) := by
  unfold applyCastEvent
  exact applyCastTargetedEvent_preserves_modes g oid targets division skipped

theorem applyRulesEvent_cast_targeted_preserves_modes (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) (evIdx? : Option Nat) :
    StackModesPreserved g (g.applyRulesEvent (.cast (.targeted oid targets division skipped)) evIdx?) := by
  unfold applyRulesEvent
  exact applyCastEvent_targeted_preserves_modes g oid targets division skipped evIdx?

private theorem setObjectAt_objects_view (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hmod : objModalView o = objModalView (g.objects[i]'hi)) :
    (g.setObjectAt i o hi hid hzone).objects.map objModalView = g.objects.map objModalView := by
  unfold setObjectAt
  apply Array.ext
  · simp [Array.size_map]
  · intro k hk1 hk2
    have hk : k < g.objects.size := by simpa [Array.size_map] using hk2
    simp only [Array.getElem_map, Array.getElem_set]
    split
    · rename_i heq; subst heq; exact hmod
    · rfl

/-- Generic projection reduction through `Game.applyChange`: every post-step in
`applyChange` (`capturedExilePerms?`, `updatePhasedOutTracking`, and
`syncBattlefieldControlChanges`) mutates `Game` solely via `setObjectAt` on
`exilePlayPermissions` or `status.*` (preserving `objModalView`), so any
projection invariant under such `setObjectAt` updates reduces directly to
`applyRulesEvent` / `applyEngineChange`. -/
private theorem applyChange_proj_mr {α : Type} (proj : Game → α)
    (hset : ∀ (g : Game) (i : Nat) (o : GameObject) (hi : i < g.objects.size)
      (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone),
      objModalView o = objModalView (g.objects[i]'hi) →
      proj (g.setObjectAt i o hi hid hzone) = proj g)
    (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    proj (g.applyChange c evIdx?) =
      proj (match c with
        | .rules r => g.applyRulesEvent r evIdx?
        | .engine e => g.applyEngineChange e evIdx?) := by
  have hph : ∀ (st : Game) (oid : ObjectId) (pIdx? : Option Nat) (pCtrl? : Option PlayerId),
      proj (setPhasedFields st oid pIdx? pCtrl?) = proj st := by
    intro st oid pIdx? pCtrl?
    unfold setPhasedFields
    split
    · exact hset _ _ _ _ _ _ rfl
    · rfl
  have hupd : ∀ (ga gb : Game) (ch : GameChange) (ev? : Option Nat),
      proj (updatePhasedOutTracking ga gb ch ev?) = proj gb := by
    intro ga gb ch ev?
    unfold updatePhasedOutTracking
    split
    · split
      · exact hph ..
      · rfl
    · split
      · rfl
      · dsimp only; split
        · split
          · exact hph ..
          · rw [hph, hph]
        · rw [hph, hph]
    · split
      · rfl
      · rw [hph, hph]
    · split
      · dsimp only; split
        · exact hph ..
        · rw [hph, hph]
      · split
        · exact hph ..
        · rfl
    · rfl
  have hsync : ∀ (st : Game) (ch : GameChange) (preBf : Array (ObjectId × Option PlayerId))
      (ev? : Option Nat),
      proj (syncBattlefieldControlChanges st ch preBf ev?) = proj st := by
    intro st ch preBf ev?
    unfold syncBattlefieldControlChanges
    extract_lets nonInitMatId?
    rw [← Array.foldl_toList]
    have hfold : ∀ (ls : List GameObject) (acc : Game),
        proj (ls.foldl (syncBattlefieldControlChangesStep st nonInitMatId? preBf ev?) acc) =
          proj acc := by
      intro ls
      induction ls with
      | nil => intro acc; rfl
      | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        unfold syncBattlefieldControlChangesStep
        extract_lets res sick' cc' echo' echoIdx'
        split
        · split
          · exact hset _ _ _ _ _ _ rfl
          · rfl
        · rfl
    exact hfold _ st
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : proj g1' = proj g1 := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p =>
      dsimp only
      split
      · exact hset _ _ _ _ _ _ rfl
      · rfl
  have hg2 : proj g2 = proj g1 := (hupd g g1' c evIdx?).trans hg1'
  split
  · exact hg2
  · exact (hsync g2 c preBf evIdx?).trans hg2

/-- Combined invariant tuple preserved identically by `pushEvent`, `closeBatch`,
`flushPendingPfeCheck`, and `setObjectAt` status updates. -/
private structure BatchStableFields where
  stack : Array StackEntry
  objViews : Array ObjModalView
  objIndex : ObjIndexView
  over : Bool
  pending : Pending
  proposedSpell : Option ProposedSpell
  tasks : Array TaskFrame
  continuations : Array ContinuationFrame
  taskStopDepths : Array Nat
  playersSize : Nat

private def batchStableFields (g : Game) : BatchStableFields :=
  { stack := g.stack
    objViews := g.objects.map objModalView
    objIndex := objIndexView g.stateIndex
    over := g.over
    pending := g.pending
    proposedSpell := g.proposedSpell
    tasks := g.tasks
    continuations := g.continuations
    taskStopDepths := g.taskStopDepths
    playersSize := g.players.size }

private theorem pushEvent_batchStableFields (g : Game) (e : GameEvent) :
    batchStableFields (g.pushEvent e) = batchStableFields g := by
  have hix := pushEvent_objIndexView g e
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

private theorem batchStableFields_setObjectAt (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hmod : objModalView o = objModalView (g.objects[i]'hi)) :
    batchStableFields (g.setObjectAt i o hi hid hzone) = batchStableFields g := by
  have hv := setObjectAt_objects_view g i o hi hid hzone hmod
  unfold batchStableFields
  rw [hv]
  unfold setObjectAt
  rfl

private theorem applyChange_batchStableFields (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    batchStableFields (g.applyChange c evIdx?) =
      batchStableFields (match c with
        | .rules r => g.applyRulesEvent r evIdx?
        | .engine e => g.applyEngineChange e evIdx?) :=
  applyChange_proj_mr batchStableFields batchStableFields_setObjectAt g c evIdx?

private theorem StackModesPreserved.of_batchStableFields {g1 g2 : Game}
    (h : batchStableFields g1 = batchStableFields g2) :
    StackModesPreserved g1 g2 :=
  StackModesPreserved.of_fields
    (congrArg BatchStableFields.stack h)
    (congrArg BatchStableFields.objViews h)
    (congrArg BatchStableFields.objIndex h)

private def isCloseSafeEngineChange : EngineChange → Bool
  | .logMsg _ | .waitingTriggers _ | .enqueueWaitingTriggers _
  | .logPlayFromExileExpired _ _ | .clearPfeCheck _
  | .object _ (.worldSupertypeSince _) => true
  | _ => false

private def isCloseSafeRulesEvent : RulesEvent → Bool
  | .player (.gainedDesignation _ _)
  | .permanent (.designation _ .ringBearer false)
  | .combat (.removedFromCombat _)
  | .delayedTrigger (.consumed _)
  | .triggerQueue (.triggered _ _ _ _ _) => true
  | _ => false

private theorem applyEngineChange_closeSafe_batchStableFields (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) (hc : isCloseSafeEngineChange c = true) :
    batchStableFields (g.applyEngineChange c evIdx?) = batchStableFields g := by
  cases c with
  | logMsg _ | waitingTriggers _ | enqueueWaitingTriggers _ =>
    unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
    dsimp only
    first | rfl | (split <;> rfl)
  | logPlayFromExileExpired _ _ | clearPfeCheck _ =>
    unfold applyEngineChange applyQueueLogPfeChange applyPfeChange
    dsimp only
    first | rfl | (split <;> rfl)
  | object oid oc =>
    cases oc with
    | worldSupertypeSince ts =>
      unfold applyEngineChange applyObjectOrStackChange
      dsimp only
      split
      · exact batchStableFields_setObjectAt g _ _ _ _ _ rfl
      · rfl
    | _ => simp [isCloseSafeEngineChange] at hc
  | _ => simp [isCloseSafeEngineChange] at hc

private theorem players_with_same_size_batchStableFields (g : Game) (ps : Array Player)
    (hsz : ps.size = g.players.size) :
    batchStableFields { g with players := ps } = batchStableFields g := by
  unfold batchStableFields
  exact congrArg (fun n =>
    ({ stack := g.stack
       objViews := g.objects.map objModalView
       objIndex := objIndexView g.stateIndex
       over := g.over
       pending := g.pending
       proposedSpell := g.proposedSpell
       tasks := g.tasks
       continuations := g.continuations
       taskStopDepths := g.taskStopDepths
       playersSize := n } : BatchStableFields)) hsz

private theorem applyRulesEvent_closeSafe_batchStableFields (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : isCloseSafeRulesEvent r = true) :
    batchStableFields (g.applyRulesEvent r evIdx?) = batchStableFields g := by
  cases r with
  | player pe =>
    cases pe with
    | gainedDesignation p d =>
      unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent
        applyPlayerRingMonarchDesignationEvent
      dsimp only
      split
      · exact players_with_same_size_batchStableFields g _ (Array.size_set _)
      · rfl
    | _ => simp [isCloseSafeRulesEvent] at hr
  | permanent pe =>
    cases pe with
    | designation snap d val =>
      cases d with
      | ringBearer =>
        cases val with
        | false =>
          unfold applyRulesEvent applyPermanentEvent applyPermanentDesignationEvent
          dsimp only
          split
          · split
            · exact players_with_same_size_batchStableFields g _ (Array.size_map ..)
            · exact players_with_same_size_batchStableFields g _ (Array.size_map ..)
          · cases snap.id with
            | none => rfl
            | some oid => exact players_with_same_size_batchStableFields g _ (Array.size_map ..)
        | true => simp [isCloseSafeRulesEvent] at hr
      | _ => simp [isCloseSafeRulesEvent] at hr
    | _ => simp [isCloseSafeRulesEvent] at hr
  | combat ce =>
    cases ce with
    | removedFromCombat snap =>
      unfold applyRulesEvent applyCombatEvent
      dsimp only
      split
      · exact batchStableFields_setObjectAt g _ _ _ _ _ rfl
      · rfl
    | _ => simp [isCloseSafeRulesEvent] at hr
  | delayedTrigger de =>
    cases de with
    | consumed dt =>
      unfold applyRulesEvent applyDelayedTriggerEvent
      dsimp only
      split <;> rfl
    | _ => simp [isCloseSafeRulesEvent] at hr
  | triggerQueue te =>
    cases te with
    | triggered _ _ _ _ _ => rfl
    | _ => simp [isCloseSafeRulesEvent] at hr
  | _ => simp [isCloseSafeRulesEvent] at hr

private theorem pushInBatch_rules_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (r : RulesEvent) (cause : EventCause) (b? : Option BatchId)
    (hr : isCloseSafeRulesEvent r = true) :
    batchStableFields (pushInBatch batchId g (.rules t r cause b?)) = batchStableFields g := by
  unfold pushInBatch
  dsimp only [GameEvent.withBatch, GameEvent.change]
  rw [applyChange_batchStableFields, applyRulesEvent_closeSafe_batchStableFields _ r _ hr]
  exact pushEvent_batchStableFields g _

private theorem pushInBatch_engine_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (c : EngineChange) (b? : Option BatchId)
    (hc : isCloseSafeEngineChange c = true) :
    batchStableFields (pushInBatch batchId g (.engine t c b?)) = batchStableFields g := by
  unfold pushInBatch
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields, applyEngineChange_closeSafe_batchStableFields _ c _ hc]
  exact pushEvent_batchStableFields g _

private theorem recordEngineInline_batchStableFields (g : Game) (c : EngineChange)
    (hc : isCloseSafeEngineChange c = true) :
    batchStableFields (recordEngineInline g c) = batchStableFields g := by
  unfold recordEngineInline
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields, applyEngineChange_closeSafe_batchStableFields _ c _ hc]
  exact pushEvent_batchStableFields g _

private theorem foldl_batchStableFields {α : Type} (xs : Array α) (f : Game → α → Game)
    (hf : ∀ acc x, batchStableFields (f acc x) = batchStableFields acc) (g : Game) :
    batchStableFields (xs.foldl f g) = batchStableFields g := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing g with
  | nil => rfl
  | cons x rest ih => rw [List.foldl_cons, ih, hf]

private theorem pushInBatch_gainedDesignation_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (p : PlayerId) (d : PlayerDesignation) (cause : Option EventCause) :
    batchStableFields (pushInBatch batchId g (GameEvent.gainedDesignation t p d cause)) =
      batchStableFields g :=
  pushInBatch_rules_batchStableFields batchId g t (.player (.gainedDesignation p d)) _ none rfl

private theorem pushInBatch_ringBearerFalse_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (snap : EventObject) (cause : EventCause) :
    batchStableFields (pushInBatch batchId g (GameEvent.designation t snap .ringBearer false cause)) =
      batchStableFields g :=
  pushInBatch_rules_batchStableFields batchId g t (.permanent (.designation snap .ringBearer false)) cause none rfl

private theorem pushInBatch_removedFromCombat_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (snap : EventObject) (cause : EventCause) :
    batchStableFields (pushInBatch batchId g (GameEvent.removedFromCombat t snap cause)) =
      batchStableFields g :=
  pushInBatch_rules_batchStableFields batchId g t (.combat (.removedFromCombat snap)) cause none rfl

private theorem pushInBatch_delayedTriggerConsumed_batchStableFields (batchId : BatchId) (g : Game)
    (t : Nat) (dt : DelayedTrigger) :
    batchStableFields (pushInBatch batchId g (GameEvent.delayedTriggerConsumed t dt)) =
      batchStableFields g :=
  pushInBatch_rules_batchStableFields batchId g t (.delayedTrigger (.consumed dt)) _ none rfl

private theorem closeBatchPlayerDesignations_batchStableFields (batchId : BatchId)
    (acc : Game) (pl : Player) :
    batchStableFields (closeBatchPlayerDesignations batchId acc pl) = batchStableFields acc := by
  unfold closeBatchPlayerDesignations
  dsimp only
  have h1 : ∀ st : Game, batchStableFields
      (if (!st.hasCitysBlessing pl.id && st.controlsAscend pl.id && decide (st.permanentCount pl.id ≥ 10)) = true then
        let st' := pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id .citysBlessing
          (cause := some (.gameRule .staticAbility)))
        pushInBatch batchId st' (GameEvent.engine st'.turnNumber
          (.logMsg s!"{st'.playerName pl.id} has the city's blessing"))
      else st) = batchStableFields st := by
    intro st
    split
    · rw [pushInBatch_engine_batchStableFields _ _ _ _ _ rfl,
          pushInBatch_gainedDesignation_batchStableFields]
    · rfl
  rw [h1]
  split
  · rw [pushInBatch_engine_batchStableFields _ _ _ _ _ rfl,
        pushInBatch_gainedDesignation_batchStableFields]
  · rfl

private theorem closeBatchRingBearer_batchStableFields (batchId : BatchId)
    (acc : Game) (pl : Player) :
    batchStableFields (closeBatchRingBearer batchId acc pl) = batchStableFields acc := by
  unfold closeBatchRingBearer
  cases hr : pl.ringBearerId with
  | none => rfl
  | some rid =>
    simp only
    cases hf : acc.findObject? rid with
    | none => exact pushInBatch_ringBearerFalse_batchStableFields ..
    | some o =>
      simp only
      split
      · rfl
      · exact pushInBatch_ringBearerFalse_batchStableFields ..

private theorem closeBatchNonCreatureCombat_batchStableFields (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o : GameObject) :
    batchStableFields (closeBatchNonCreatureCombat pre batchId acc o) = batchStableFields acc := by
  unfold closeBatchNonCreatureCombat
  extract_lets acc1
  have hb : batchStableFields acc1 = batchStableFields acc := by
    dsimp only [acc1]
    split
    · exact pushInBatch_removedFromCombat_batchStableFields ..
    · rfl
  cases ht : o.status.attackingTarget with
  | none => exact hb
  | some tgt =>
    cases tgt with
    | player _ => exact hb
    | planeswalker pwId =>
      simp only
      cases hf : acc1.findObject? pwId with
      | none => exact hb
      | some pw =>
        simp only
        split
        · exact (pushInBatch_removedFromCombat_batchStableFields ..).trans hb
        · exact hb
    | battle bId =>
      simp only
      cases hf : acc1.findObject? bId with
      | none => exact hb
      | some b =>
        simp only
        split
        · exact (pushInBatch_removedFromCombat_batchStableFields ..).trans hb
        · exact hb

private theorem closeBatchConsumeDelayed_batchStableFields (batchId : BatchId)
    (acc : Game) (item : PlayerId × DelayedTriggerKind × EventCause) :
    batchStableFields (closeBatchConsumeDelayed batchId acc item) = batchStableFields acc := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · exact pushInBatch_delayedTriggerConsumed_batchStableFields ..
  · rfl

private theorem closeBatchEnqueueStep_batchStableFields (batchId : BatchId)
    (preWaiting : Array WaitingTrigger)
    (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) :
    batchStableFields (closeBatchEnqueueStep batchId preWaiting st wt).1 =
      batchStableFields st.1 := by
  rcases st with ⟨acc, q, coal⟩
  unfold closeBatchEnqueueStep
  dsimp only
  split
  · split
    · rfl
    · exact pushInBatch_engine_batchStableFields _ _ _ _ _ rfl
  · unfold recordTriggeredWithOrigin GameEvent.triggered GameEvent.withBatch
    dsimp only [GameEvent.change]
    rw [applyChange_batchStableFields]
    exact pushEvent_batchStableFields acc _

private theorem enqueueWaitingTriggers_batchStableFields (st : Game) (q : Array WaitingTrigger) :
    batchStableFields (st.enqueueWaitingTriggers q) = batchStableFields st := by
  unfold enqueueWaitingTriggers
  dsimp only
  split
  · rfl
  · rw [applyEngineChange_closeSafe_batchStableFields _ _ _ rfl]
    exact pushEvent_batchStableFields st _

private theorem closeBatchWorldSupertypes_batchStableFields (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) (g : Game) :
    batchStableFields (closeBatchWorldSupertypes pre batchId batchEvents g) =
      batchStableFields g := by
  unfold closeBatchWorldSupertypes
  have h1 : batchStableFields (g.battlefield.foldl (closeBatchWorldSupertype pre batchId) g) =
      batchStableFields g :=
    foldl_batchStableFields g.battlefield (closeBatchWorldSupertype pre batchId) (fun acc o => by
      unfold closeBatchWorldSupertype
      split
      · rfl
      · rfl
      · exact pushInBatch_engine_batchStableFields _ _ _ _ _ rfl
      · exact pushInBatch_engine_batchStableFields _ _ _ _ _ rfl) g
  dsimp only
  split
  · rw [foldl_batchStableFields pre.battlefield (closeBatchWorldSupertypePhasedOut pre batchId)
      (fun acc prev => by
        unfold closeBatchWorldSupertypePhasedOut
        split
        · rfl
        · cases acc.findObject? prev.id with
          | none => rfl
          | some cur =>
            dsimp only
            split
            · exact pushInBatch_engine_batchStableFields _ _ _ _ _ rfl
            · rfl) _, h1]
  · exact h1

/-- CR 115.8: `closeBatch` unconditionally preserves `batchStableFields` (every
stack entry, every object's modal view, object index, `taskStopDepths`,
`players.size`, and all idle fields). -/
private theorem closeBatch_batchStableFields (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) :
    batchStableFields (g.closeBatch pre batchId batchEvents) = batchStableFields g := by
  unfold closeBatch
  split
  · rfl
  · extract_lets g1 g2 g3 wts firedDelayed g3' preWaiting res g4
    rw [closeBatchWorldSupertypes_batchStableFields]
    have hg1 : batchStableFields g1 = batchStableFields g :=
      foldl_batchStableFields _ _ (closeBatchPlayerDesignations_batchStableFields batchId) g
    have hg2 : batchStableFields g2 = batchStableFields g1 :=
      foldl_batchStableFields _ _ (closeBatchRingBearer_batchStableFields batchId) g1
    have hg3 : batchStableFields g3 = batchStableFields g2 :=
      foldl_batchStableFields _ _ (closeBatchNonCreatureCombat_batchStableFields pre batchId) g2
    have hg3' : batchStableFields g3' = batchStableFields g3 :=
      foldl_batchStableFields _ _ (closeBatchConsumeDelayed_batchStableFields batchId) g3
    have henq : ∀ (xs : Array WaitingTrigger) (pw : Array WaitingTrigger)
        (s : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
        batchStableFields (xs.foldl (closeBatchEnqueueStep batchId pw) s).1 =
          batchStableFields s.1 := by
      intro xs pw s
      rw [← Array.foldl_toList]
      induction xs.toList generalizing s with
      | nil => rfl
      | cons wt rest ih =>
        rw [List.foldl_cons, ih, closeBatchEnqueueStep_batchStableFields]
    have hres : batchStableFields res.1 = batchStableFields g3' := henq wts preWaiting _
    dsimp only [g4]
    split
    · exact hg3.trans (hg2.trans hg1)
    · split
      · exact hres.trans (hg3'.trans (hg3.trans (hg2.trans hg1)))
      · exact (enqueueWaitingTriggers_batchStableFields res.1 res.2.1).trans
          (hres.trans (hg3'.trans (hg3.trans (hg2.trans hg1))))

private theorem flushPfeStep_batchStableFields (k : Bool)
    (st : Game × Array ObjectId) (oid : ObjectId) :
    batchStableFields (flushPfeStep k st oid).1 = batchStableFields st.1 := by
  rcases st with ⟨acc, clearAcc⟩
  unfold flushPfeStep
  dsimp only
  cases acc.findObject? oid with
  | none => rfl
  | some o =>
    cases hz : (o.zone == .exile) with
    | false => simp only [hz, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hz, ↓reduceIte]
      cases hexp : ((acc.activePlayPermissions o).isEmpty &&
          !acc.livingPlayers.any (fun pl => acc.mayCastExiledBySource pl.id o)) with
      | true =>
        simp only [↓reduceIte]
        exact recordEngineInline_batchStableFields acc _ rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases k <;> rfl

private theorem flushPendingPfeCheck_batchStableFields (g : Game) (k : Bool) :
    batchStableFields (g.flushPendingPfeCheck k) = batchStableFields g := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · have hfold : ∀ (xs : Array ObjectId) (st : Game × Array ObjectId),
        batchStableFields (xs.foldl (flushPfeStep k) st).1 = batchStableFields st.1 := by
      intro xs st
      rw [← Array.foldl_toList]
      induction xs.toList generalizing st with
      | nil => rfl
      | cons oid rest ih => rw [List.foldl_cons, ih, flushPfeStep_batchStableFields]
    dsimp only
    split
    · exact hfold g.pendingPfeCheck (g, #[])
    · rw [recordEngineInline_batchStableFields _ _ rfl]
      exact hfold g.pendingPfeCheck (g, #[])

theorem closeBatch_preserves_modes (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) :
    StackModesPreserved g (g.closeBatch pre batchId batchEvents) :=
  StackModesPreserved.of_batchStableFields (closeBatch_batchStableFields g pre batchId batchEvents).symm

theorem flushPendingPfeCheck_preserves_modes (g : Game) (keepStillPlayable : Bool) :
    StackModesPreserved g (g.flushPendingPfeCheck keepStillPlayable) :=
  StackModesPreserved.of_batchStableFields (flushPendingPfeCheck_batchStableFields g keepStillPlayable).symm

private theorem applyCastTargetedEvent_batchStableFields (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) :
    batchStableFields (g.applyCastTargetedEvent oid targets division skipped) =
      { batchStableFields g with
        stack := (g.applyCastTargetedEvent oid targets division skipped).stack } := by
  unfold applyCastTargetedEvent
  split <;> rfl

private theorem applyCastTargetedEvent_stack_some (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) (i : Nat)
    (h : g.stack.findIdx? (·.objectId == oid) = some i) :
    (g.applyCastTargetedEvent oid targets division skipped).stack =
      let hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let se := g.stack[i]'hi
      g.stack.set i
        { se with
          targets := targets
          dividedDamage := division
          targetsAnnounced := true
          skippedOptionalSlots := if skipped.isEmpty then se.skippedOptionalSlots else skipped } hi := by
  unfold applyCastTargetedEvent
  split
  · rename_i j h'
    have hij : j = i := by rw [h] at h'; injection h' with hij'; exact hij'.symm
    subst hij
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

private theorem applyCastTargetedEvent_stack_none (g : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat)
    (h : g.stack.findIdx? (·.objectId == oid) = none) :
    (g.applyCastTargetedEvent oid targets division skipped).stack = g.stack := by
  unfold applyCastTargetedEvent
  split
  · rename_i j h'
    rw [h] at h'
    cases h'
  · rfl

private theorem applyCastTargetedEvent_stack_of_stack (g1 g2 : Game) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat)
    (hstk : g1.stack = g2.stack) :
    (g1.applyCastTargetedEvent oid targets division skipped).stack =
      (g2.applyCastTargetedEvent oid targets division skipped).stack := by
  cases h1 : g1.stack.findIdx? (·.objectId == oid) with
  | none =>
    have h2 : g2.stack.findIdx? (·.objectId == oid) = none := by rw [← hstk]; exact h1
    rw [applyCastTargetedEvent_stack_none g1 oid targets division skipped h1,
      applyCastTargetedEvent_stack_none g2 oid targets division skipped h2, hstk]
  | some i =>
    have h2 : g2.stack.findIdx? (·.objectId == oid) = some i := by rw [← hstk]; exact h1
    rw [applyCastTargetedEvent_stack_some g1 oid targets division skipped i h1,
      applyCastTargetedEvent_stack_some g2 oid targets division skipped i h2]
    dsimp only
    apply Array.ext
    · simp [hstk]
    · intro k hk1 hk2
      by_cases hki : k = i
      · subst hki
        simp only [Array.getElem_set_self]
        congr 1 <;> simp [hstk]
      · simp [hstk]

private theorem record_targeted_batchStableFields (g : Game) (turn : Nat) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) :
    batchStableFields (g.record (GameEvent.targeted turn oid targets (division := division) (skippedOptionalSlots := skipped))) =
      batchStableFields (g.applyCastTargetedEvent oid targets division skipped) := by
  unfold record applyEvent GameEvent.targeted
  have hsingle : ∀ (g0 : Game) (bid : BatchId),
      batchStableFields g0 = batchStableFields g →
      batchStableFields (g0.applySingleRulesEventInBatch bid
        (GameEvent.rules turn (.cast (.targeted oid targets division skipped)) (.gameRule .spellCast))).1 =
      batchStableFields (g.applyCastTargetedEvent oid targets division skipped) := by
    intro g0 bid h0
    unfold applySingleRulesEventInBatch
    dsimp only
    generalize g0.resolveCauseInBatch
      ((g0.currentBatch.map (fun (x : BatchId × Option EventCause) => x.2)).join) (.gameRule .spellCast) = rc
    rcases rc with ⟨cause', bumpId?, nextBatchCause?⟩
    dsimp only [GameEvent.change]
    have hstep :
        batchStableFields (({ g0.pushEvent (GameEvent.rules turn (.cast (.targeted oid targets division skipped)) cause' (some bid)) with
          nextBatchId := max g0.nextBatchId (bid.raw + 1)
          currentBatch := g0.currentBatch.map (fun (p : BatchId × Option EventCause) => (p.1, nextBatchCause?)) }).applyChange
          (.rules (.cast (.targeted oid targets division skipped))) (some g0.events.size)) =
        batchStableFields (g.applyCastTargetedEvent oid targets division skipped) := by
      rw [applyChange_batchStableFields]
      let gMid : Game :=
        { g0.pushEvent (GameEvent.rules turn (.cast (.targeted oid targets division skipped)) cause' (some bid)) with
          nextBatchId := max g0.nextBatchId (bid.raw + 1)
          currentBatch := g0.currentBatch.map (fun (p : BatchId × Option EventCause) => (p.1, nextBatchCause?)) }
      have hpush : batchStableFields gMid = batchStableFields g :=
        (pushEvent_batchStableFields g0 _).trans h0
      change batchStableFields (gMid.applyCastTargetedEvent oid targets division skipped) =
        batchStableFields (g.applyCastTargetedEvent oid targets division skipped)
      rw [applyCastTargetedEvent_batchStableFields gMid, applyCastTargetedEvent_batchStableFields g,
        applyCastTargetedEvent_stack_of_stack gMid g oid targets division skipped (congrArg BatchStableFields.stack hpush),
        hpush]
    cases bumpId? with
    | none => exact hstep
    | some _ => exact hstep
  cases hcb : g.currentBatch with
  | some p => exact hsingle g p.1 rfl
  | none =>
    dsimp only
    split
    · rw [closeBatch_batchStableFields]
      exact hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩ rfl
    · rw [flushPendingPfeCheck_batchStableFields, closeBatch_batchStableFields]
      exact hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩ rfl

/-- CR 115.8: Recording a `GameEvent.targeted` rules event unconditionally
preserves every stack entry's chosen mode(s) and every object's modal fields. -/
theorem record_targeted_preserves_modes (g : Game) (turn : Nat) (oid : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) :
    StackModesPreserved g
      (g.record (GameEvent.targeted turn oid targets (division := division) (skippedOptionalSlots := skipped))) :=
  (applyCastTargetedEvent_preserves_modes g oid targets division skipped).trans
    (StackModesPreserved.of_batchStableFields
      (record_targeted_batchStableFields g turn oid targets division skipped).symm)

/-- CR 115.8: `Game.setStackEntryTargets` unconditionally preserves every stack
entry's `chosenMode` and `extraModes`, every object's `abilityEffect` and
`triggeredAbility`, `chosenModeOf`, and `chosenModesOf`. -/
theorem setStackEntryTargets_preserves_modes (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) :
    StackModesPreserved g (g.setStackEntryTargets oid targets division) := by
  unfold setStackEntryTargets
  exact record_targeted_preserves_modes g g.turnNumber oid targets division _

theorem setStackEntryTargets_stack (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) :
    (g.setStackEntryTargets oid targets division).stack =
      (g.applyCastTargetedEvent oid targets division
        ((g.stackEntry? oid).map (·.skippedOptionalSlots) |>.getD #[])).stack := by
  unfold setStackEntryTargets
  exact congrArg BatchStableFields.stack (record_targeted_batchStableFields g g.turnNumber oid targets division _)

theorem setStackEntryTargets_preserves_chosenModeOf (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) (o : GameObject) :
    (g.setStackEntryTargets oid targets division).chosenModeOf o = g.chosenModeOf o :=
  ((setStackEntryTargets_preserves_modes g oid targets division).chosenModeOf o).symm

theorem setStackEntryTargets_preserves_chosenModesOf (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) (o : GameObject) :
    (g.setStackEntryTargets oid targets division).chosenModesOf o = g.chosenModesOf o :=
  ((setStackEntryTargets_preserves_modes g oid targets division).chosenModesOf o).symm

theorem setStackEntryTargets_preserves_abilityEffect (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) (id : ObjectId) :
    ((g.setStackEntryTargets oid targets division).findObject? id).map (·.abilityEffect) =
      (g.findObject? id).map (·.abilityEffect) :=
  ((setStackEntryTargets_preserves_modes g oid targets division).findObject?_abilityEffect id).symm

theorem setStackEntryTargets_preserves_triggeredAbility (g : Game) (oid : ObjectId)
    (targets : Array Target) (division : Array Nat := #[]) (id : ObjectId) :
    ((g.setStackEntryTargets oid targets division).findObject? id).map (·.triggeredAbility) =
      (g.findObject? id).map (·.triggeredAbility) :=
  ((setStackEntryTargets_preserves_modes g oid targets division).findObject?_triggeredAbility id).symm

private theorem logMsg_batchStableFields (g : Game) (msg : String) :
    batchStableFields (g.logMsg msg) = batchStableFields g := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields, applyEngineChange_closeSafe_batchStableFields _ _ _ rfl]
  exact pushEvent_batchStableFields g _

theorem logMsg_preserves_modes (g : Game) (msg : String) :
    StackModesPreserved g (g.logMsg msg) :=
  StackModesPreserved.of_batchStableFields (logMsg_batchStableFields g msg).symm

private theorem change_pending_batchStableFields (g : Game) (p : Pending) :
    batchStableFields (g.change (.pending p)) = { batchStableFields g with pending := p } := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber (.pending p))
  dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA]
  unfold batchStableFields
  rw [hix]
  rfl

theorem change_pending_preserves_modes (g : Game) (p : Pending) :
    StackModesPreserved g (g.change (.pending p)) := by
  have hbf := change_pending_batchStableFields g p
  exact StackModesPreserved.of_fields
    (congrArg BatchStableFields.stack hbf).symm
    (congrArg BatchStableFields.objViews hbf).symm
    (congrArg BatchStableFields.objIndex hbf).symm

private theorem change_pushContinuationFrame_batchStableFields (g : Game) (cf : ContinuationFrame) :
    batchStableFields (g.change (.pushContinuationFrame cf)) =
      { batchStableFields g with continuations := g.continuations.push cf } := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber (.pushContinuationFrame cf))
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

private theorem change_popContinuationFrame_batchStableFields (g : Game) :
    batchStableFields (g.change .popContinuationFrame) =
      { batchStableFields g with continuations := g.continuations.pop } := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber .popContinuationFrame)
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

private theorem change_popTask_batchStableFields (g : Game) :
    batchStableFields (g.change .popTask) =
      { batchStableFields g with
        tasks := g.tasks.pop
        taskStopDepths := g.taskStopDepths.map (min · g.tasks.pop.size) } := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber .popTask)
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange]
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

private theorem change_priority_batchStableFields (g : Game) (p : PlayerId) :
    batchStableFields (g.change (.priority p)) = batchStableFields g := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber (.priority p))
  dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA]
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

private theorem change_consecutivePasses_batchStableFields (g : Game) (n : Nat) :
    batchStableFields (g.change (.consecutivePasses n)) = batchStableFields g := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_batchStableFields]
  have hix := pushEvent_objIndexView g (GameEvent.engine g.turnNumber (.consecutivePasses n))
  dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeB]
  unfold batchStableFields
  rw [hix]
  unfold pushEvent
  rfl

theorem change_pushContinuationFrame_preserves_modes (g : Game) (cf : ContinuationFrame) :
    StackModesPreserved g (g.change (.pushContinuationFrame cf)) := by
  have hbf := change_pushContinuationFrame_batchStableFields g cf
  exact StackModesPreserved.of_fields
    (congrArg BatchStableFields.stack hbf).symm
    (congrArg BatchStableFields.objViews hbf).symm
    (congrArg BatchStableFields.objIndex hbf).symm

theorem beginResolutionChoice_preserves_modes (g : Game) (p : PlayerId)
    (choice : ResolutionChoice) (msg : String := "") :
    StackModesPreserved g (g.beginResolutionChoice p choice msg) := by
  unfold beginResolutionChoice
  extract_lets g1 g2
  have h01 : StackModesPreserved g g1 := by
    dsimp only [g1]
    split
    · exact change_pushContinuationFrame_preserves_modes g {}
    · exact StackModesPreserved.refl g
  have h12 : StackModesPreserved g1 g2 :=
    change_pending_preserves_modes g1 (.resolutionChoice p choice)
  refine (h01.trans h12).trans ?_
  split
  · exact StackModesPreserved.refl g2
  · exact logMsg_preserves_modes g2 msg

/-! ## Section 3: Retargeting Helpers & Target Legality Enforcement -/

/-- CR 115.8: `retargetAnswerToTarget?` interprets `.mode idx` solely as a
player target `Target.player ⟨idx⟩` (never as a mode index change). -/
theorem retargetAnswerToTarget?_mode_lt (g : Game) (idx : Nat) (hlt : idx < g.players.size) :
    retargetAnswerToTarget? g (.mode idx) = some (Target.player ⟨idx⟩) := by
  change (if idx < g.players.size then some (Target.player ⟨idx⟩) else none) = some (Target.player ⟨idx⟩)
  simp [hlt]

theorem retargetAnswerToTarget?_mode_ge (g : Game) (idx : Nat) (hge : g.players.size ≤ idx) :
    retargetAnswerToTarget? g (.mode idx) = none := by
  change (if idx < g.players.size then some (Target.player ⟨idx⟩) else none) = none
  have hnot : ¬ idx < g.players.size := Nat.not_lt.mpr hge
  simp [hnot]

theorem retargetAnswerToTarget?_objects_single_bf (g : Game) (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o) (hbf : o.isOnBattlefield = true) :
    retargetAnswerToTarget? g (.objects #[id]) = some (Target.permanent id) := by
  change (match g.findObject? id with
    | some o => some (if o.isOnBattlefield then Target.permanent id else Target.card id)
    | none => some (Target.permanent id)) = some (Target.permanent id)
  rw [hfind]
  dsimp only
  rw [hbf]
  rfl

theorem retargetAnswerToTarget?_objects_single_nonbf (g : Game) (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o) (hbf : o.isOnBattlefield = false) :
    retargetAnswerToTarget? g (.objects #[id]) = some (Target.card id) := by
  change (match g.findObject? id with
    | some o => some (if o.isOnBattlefield then Target.permanent id else Target.card id)
    | none => some (Target.permanent id)) = some (Target.card id)
  rw [hfind]
  dsimp only
  rw [hbf]
  rfl

theorem retargetAnswerToTarget?_accept_none (g : Game) :
    retargetAnswerToTarget? g .accept = none := rfl

theorem retargetAnswerToTarget?_decline_none (g : Game) :
    retargetAnswerToTarget? g .decline = none := rfl

theorem retargetAnswerToTarget?_name_none (g : Game) (s : String) :
    retargetAnswerToTarget? g (.name s) = none := rfl

/-- CR 115.8: `commitStagedSpellTargets` unconditionally preserves every stack
entry's chosen mode(s) and every object's `abilityEffect` / `triggeredAbility`. -/
theorem commitStagedSpellTargets_preserves_modes (g : Game) (spellId : ObjectId)
    (staged : Array Target) :
    StackModesPreserved g (g.commitStagedSpellTargets spellId staged) := by
  unfold commitStagedSpellTargets
  split
  · exact StackModesPreserved.refl g
  · split
    · split
      · exact StackModesPreserved.refl g
      · dsimp only
        split
        · exact (setStackEntryTargets_preserves_modes g spellId staged _).trans
            (logMsg_preserves_modes _ _)
        · exact logMsg_preserves_modes g _
    · exact logMsg_preserves_modes g _

/-- CR 115.8: When `staged` fails `validTargetArrayForEntry` against the chosen
mode's `targetSpecOf` (for example, because a target is only legal for another
mode), `commitStagedSpellTargets` leaves both targets and modes unchanged. -/
theorem commitStagedSpellTargets_invalid_keeps_stack (g : Game) (spellId : ObjectId)
    (staged : Array Target) (e : StackEntry) (spell : GameObject)
    (hneEmpty : staged.isEmpty = false)
    (hse : g.stack.find? (fun s => s.objectId == spellId) = some e)
    (hobj : g.findObject? spellId = some spell)
    (hneSame : (staged == e.targets) = false)
    (hinv : g.validTargetArrayForEntry e spell (g.targetSpecOf spell) staged true = false) :
    (g.commitStagedSpellTargets spellId staged).stack = g.stack := by
  unfold commitStagedSpellTargets
  simp only [hneEmpty, Bool.false_eq_true, ↓reduceIte, hse, hobj, hneSame, hinv]
  exact congrArg BatchStableFields.stack (logMsg_batchStableFields g "That target stays unchanged")

/-- CR 115.8: `offerSpellRetarget` unconditionally preserves chosen modes and
`abilityEffect` / `triggeredAbility` (whether opening `.retargetStackObjects`
or committing staged targets). -/
theorem offerSpellRetarget_preserves_modes (g : Game) (controller : PlayerId)
    (spellId : ObjectId) (index : Nat) (staged : Array Target := #[])
    (mustChange : Bool := false) :
    StackModesPreserved g (g.offerSpellRetarget controller spellId index staged mustChange) := by
  unfold offerSpellRetarget
  split
  · exact StackModesPreserved.refl g
  · split
    · exact beginResolutionChoice_preserves_modes g controller _ _
    · exact commitStagedSpellTargets_preserves_modes g spellId staged

/-- Pre-`finishResolutionChoice` commit step of `advanceRetarget`. -/
def advanceRetargetCommit (g : Game) (targets : Array ObjectId)
    (staged : Array Target) (strictErrors mustChange : Bool) : Game :=
  match targets[0]? with
  | some c =>
    match g.stackEntry? c, g.findObject? c with
    | some e, some obj =>
      if staged.isEmpty || staged == e.targets then g
      else
        let spec := g.targetSpecOf obj
        if g.validTargetArrayForEntry e obj spec staged (allowUnchangedIllegal := true) then
          let g := g.setStackEntryTargets c staged (dividedDamage := e.dividedDamage)
          if strictErrors && !mustChange then g else g.logMsg "A new target is chosen for the spell"
        else
          g.logMsg (if strictErrors && !mustChange then "Those targets stay unchanged" else "That target stays unchanged")
    | _, _ => if strictErrors && !mustChange then g else g.logMsg "The spell is no longer on the stack"
  | none => g

theorem advanceRetargetCommit_preserves_modes (g : Game) (targets : Array ObjectId)
    (staged : Array Target) (strictErrors mustChange : Bool) :
    StackModesPreserved g (advanceRetargetCommit g targets staged strictErrors mustChange) := by
  unfold advanceRetargetCommit
  cases h0 : targets[0]? with
  | none => exact StackModesPreserved.refl g
  | some c =>
    cases hse : g.stackEntry? c with
    | none =>
      simp only [hse]
      split
      · exact StackModesPreserved.refl g
      · exact logMsg_preserves_modes g _
    | some e =>
      cases hobj : g.findObject? c with
      | none =>
        simp only [hse, hobj]
        split
        · exact StackModesPreserved.refl g
        · exact logMsg_preserves_modes g _
      | some obj =>
        simp only [hse, hobj]
        split
        · exact StackModesPreserved.refl g
        · split
          · refine (setStackEntryTargets_preserves_modes g c staged e.dividedDamage).trans ?_
            split
            · exact StackModesPreserved.refl _
            · exact logMsg_preserves_modes _ _
          · exact logMsg_preserves_modes g _

theorem advanceRetarget_nextSlot_eq (g : Game) (p : PlayerId) (targets : Array ObjectId)
    (slotIdx slotCount : Nat) (staged : Array Target) (strictErrors mustChange : Bool)
    (hlt : slotIdx + 1 < slotCount) :
    advanceRetarget g p targets slotIdx slotCount staged strictErrors mustChange =
      g.change (.pending (.resolutionChoice p
        (.retargetStackObjects targets (slotIdx + 1) staged strictErrors mustChange))) := by
  unfold advanceRetarget
  simp [hlt]

theorem advanceRetarget_nextSlot_preserves_modes (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx slotCount : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (hlt : slotIdx + 1 < slotCount) :
    StackModesPreserved g
      (advanceRetarget g p targets slotIdx slotCount staged strictErrors mustChange) := by
  rw [advanceRetarget_nextSlot_eq g p targets slotIdx slotCount staged strictErrors mustChange hlt]
  exact change_pending_preserves_modes g _

theorem advanceRetarget_nextTarget_preserves_modes (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx slotCount : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hge : slotCount ≤ slotIdx + 1)
    (hmore : (targets.extract 1 targets.size).isEmpty = false) :
    StackModesPreserved g
      (advanceRetarget g p targets slotIdx slotCount staged strictErrors mustChange) := by
  have hnot : ¬ slotIdx + 1 < slotCount := Nat.not_lt.mpr hge
  unfold advanceRetarget
  simp only [hnot, ↓reduceIte, hmore, Bool.false_eq_true]
  exact (advanceRetargetCommit_preserves_modes g targets staged strictErrors mustChange).trans
    (change_pending_preserves_modes _ _)

theorem advanceRetarget_final_eq (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx slotCount : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hge : slotCount ≤ slotIdx + 1)
    (hdone : (targets.extract 1 targets.size).isEmpty = true) :
    advanceRetarget g p targets slotIdx slotCount staged strictErrors mustChange =
      (advanceRetargetCommit g targets staged strictErrors mustChange).finishResolutionChoice := by
  have hnot : ¬ slotIdx + 1 < slotCount := Nat.not_lt.mpr hge
  unfold advanceRetarget advanceRetargetCommit
  simp only [hnot, ↓reduceIte]
  simp only [hdone, ↓reduceIte]
  cases targets[0]? with
  | none => rfl
  | some c =>
    cases g.stackEntry? c <;> cases g.findObject? c <;> rfl

/-- CR 115.8: Unconditional mode-preservation theorem for `advanceRetarget`:
every branch either preserves `StackModesPreserved g g'` directly (next slot /
next target object) or equals `gMid.finishResolutionChoice` where
`StackModesPreserved g gMid` holds. -/
theorem advanceRetarget_preserves_modes_step (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx slotCount : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) :
    let g' := advanceRetarget g p targets slotIdx slotCount staged strictErrors mustChange
    StackModesPreserved g g' ∨
      ∃ gMid, g' = gMid.finishResolutionChoice ∧ StackModesPreserved g gMid := by
  by_cases hlt : slotIdx + 1 < slotCount
  · exact Or.inl (advanceRetarget_nextSlot_preserves_modes g p targets slotIdx slotCount staged strictErrors mustChange hlt)
  · have hge : slotCount ≤ slotIdx + 1 := Nat.le_of_not_lt hlt
    cases hmore : (targets.extract 1 targets.size).isEmpty with
    | false =>
      exact Or.inl (advanceRetarget_nextTarget_preserves_modes g p targets slotIdx slotCount staged strictErrors mustChange hge hmore)
    | true =>
      refine Or.inr ⟨advanceRetargetCommit g targets staged strictErrors mustChange, ?_,
        advanceRetargetCommit_preserves_modes g targets staged strictErrors mustChange⟩
      exact advanceRetarget_final_eq g p targets slotIdx slotCount staged strictErrors mustChange hge hmore

/-- Post-resolution-choice state where an `.afterSba` priority driver sits alone
on `g.tasks` with no pending waiting/state/unannounced triggers, so
`finishResolutionChoice` runs the real trampoline to completion and grants
priority cleanly without modifying the stack or any modal object. -/
structure AfterSbaPriorityReady (g : Game) (p : PlayerId) : Prop where
  over_false : g.over = false
  pending_none : g.pending = .none
  proposed_none : g.proposedSpell = none
  tasks_eq : g.tasks = #[.driver (.receivePriority p .afterSba)]
  conts_all_empty : ∀ f ∈ g.continuations.toList, f = {}
  stops_empty : g.taskStopDepths = #[]
  waiting_empty : g.waitingTriggers = #[]
  no_trig_targets : g.triggerNeedingTargets = none
  players_aligned : PlayerSeatsAligned g.players
  no_bf_triggers : ∀ (st : Game) (o : GameObject),
    st.objects = g.objects → st.activeEffects = g.activeEffects →
    objIndexView st.stateIndex = objIndexView g.stateIndex →
    o ∈ st.battlefield.toList → st.triggeredAbilities o = #[]

private theorem conts_any_ne_empty_false {cs : Array ContinuationFrame}
    (h : ∀ f ∈ cs.toList, f = {}) :
    cs.any (· != {}) = false := by
  rw [← Array.any_toList, List.any_eq_false]
  intro f hf
  rw [h f hf]
  decide

private theorem topFrame_of_conts_all_empty (g : Game)
    (h : ∀ f ∈ g.continuations.toList, f = {}) :
    g.topFrame = {} := by
  unfold topFrame
  cases hback : g.continuations.back? with
  | none => rfl
  | some f =>
    simp only [Option.getD_some]
    apply h f
    rw [Array.back?_eq_getElem?] at hback
    cases hsz : g.continuations.size with
    | zero => simp [hsz] at hback
    | succ n =>
      have hlt : n < g.continuations.size := by omega
      simp only [hsz, Nat.add_sub_cancel, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hback
      subst hback
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)

private theorem conts_all_empty_pop {cs : Array ContinuationFrame}
    (h : ∀ f ∈ cs.toList, f = {}) :
    ∀ f ∈ cs.pop.toList, f = {} := by
  intro f hf
  have ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hf
  have hpop : i < cs.pop.size := by simpa using hi
  have hlt : i < cs.size := by simp at hpop; omega
  have heq : cs[i]'hlt = f := by
    have h1 : cs.pop[i]'hpop = f := by simpa using hget
    simpa [Array.getElem_pop] using h1
  rw [← heq]
  exact h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))

private theorem forIn_id_eq_init {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hf : ∀ a ∈ xs.toList, f a init = .yield init) :
    Id.run (forIn xs init f) = init := by
  change forIn xs init f = init
  rw [← Array.forIn_toList]
  have hlist : ∀ (ys : List α), (∀ a ∈ ys, f a init = .yield init) → forIn ys init f = init := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      rw [List.forIn_cons]
      have hy : f y init = .yield init := hys y (List.mem_cons_self ..)
      have hrest : ∀ a ∈ rest, f a init = .yield init :=
        fun a ha => hys a (List.mem_cons_of_mem _ ha)
      change (match f y init with | .done b => b | .yield b => forIn rest b f) = init
      rw [hy]
      exact ih hrest
  exact hlist xs.toList hf

private theorem queueStateTriggers_eq_self_of_no_bf_triggers (g : Game)
    (h : ∀ o ∈ g.battlefield.toList, g.triggeredAbilities o = #[]) :
    g.queueStateTriggers = g := by
  unfold queueStateTriggers
  apply forIn_id_eq_init
  intro o ho
  cases hctrl : g.controllerOf o with
  | none => simp only [hctrl]; rfl
  | some ctrl =>
    cases hlive : g.stillInGame ctrl with
    | false => simp only [hctrl, hlive, Bool.false_eq_true, ↓reduceIte]; rfl
    | true =>
      have hempty : ∀ (f : TriggeredAbility → Game → Id (ForInStep Game)),
          forIn (#[] : Array TriggeredAbility) g f = g := by
        intro f; rw [← Array.forIn_toList]; rfl
      dsimp only
      simp only [hctrl, hlive, ↓reduceIte, h o ho, hempty]
      rfl

private theorem change_popContinuationFrame_raw_fields (g : Game) :
    (g.change .popContinuationFrame).objects = g.objects ∧
    (g.change .popContinuationFrame).activeEffects = g.activeEffects ∧
    (g.change .popContinuationFrame).waitingTriggers = g.waitingTriggers ∧
    (g.change .popContinuationFrame).players = g.players := by
  have hproj : ∀ {α : Type} (f : Game → α)
      (_hset : ∀ st i o hi hid hzone, f (st.setObjectAt i o hi hid hzone) = f st)
      (_hpop : ∀ st, f (st.applyEngineChange .popContinuationFrame (some g.events.size)) = f st)
      (_hpush : f (g.pushEvent (GameEvent.engine g.turnNumber .popContinuationFrame)) = f g),
      f (g.change .popContinuationFrame) = f g := by
    intro α f hset hpop hpush
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_mr f (fun st i o hi hid hzone _ => hset st i o hi hid hzone)]
    dsimp only
    exact (hpop _).trans hpush
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold change applyEngineEvent; dsimp only [GameEvent.change]
    unfold applyChange
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange,
      updatePhasedOutTracking, pushEvent]
    rfl
  · exact hproj (·.activeEffects) (fun _ _ _ _ _ _ => rfl) (fun _ => rfl) rfl
  · exact hproj (·.waitingTriggers) (fun _ _ _ _ _ _ => rfl) (fun _ => rfl) rfl
  · exact hproj (·.players) (fun _ _ _ _ _ _ => rfl) (fun _ => rfl) rfl

private theorem popEmptyTopContinuationFramesAux_preserves (k : Nat) (g : Game) (fuel : Nat)
    (hce : ∀ f ∈ g.continuations.toList, f = {}) :
    let g' := popEmptyTopContinuationFramesAux k g fuel
    batchStableFields g' = { batchStableFields g with continuations := g'.continuations } ∧
    (∀ f ∈ g'.continuations.toList, f = {}) ∧
    g'.objects = g.objects ∧
    g'.activeEffects = g.activeEffects ∧
    g'.waitingTriggers = g.waitingTriggers ∧
    g'.players = g.players := by
  induction fuel generalizing g with
  | zero => exact ⟨rfl, hce, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    unfold popEmptyTopContinuationFramesAux
    split
    · have hpopBf := change_popContinuationFrame_batchStableFields g
      have hpopRaw := change_popContinuationFrame_raw_fields g
      have hpopCont : (g.change .popContinuationFrame).continuations = g.continuations.pop :=
        congrArg BatchStableFields.continuations hpopBf
      have hpopCe : ∀ f ∈ (g.change .popContinuationFrame).continuations.toList, f = {} := by
        rw [hpopCont]
        exact conts_all_empty_pop hce
      rcases ih (g.change .popContinuationFrame) hpopCe with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨?_, h2, h3.trans hpopRaw.1, h4.trans hpopRaw.2.1, h5.trans hpopRaw.2.2.1, h6.trans hpopRaw.2.2.2⟩
      rw [h1, hpopBf]
    · exact ⟨rfl, hce, rfl, rfl, rfl, rfl⟩

private theorem popEmptyTopContinuationFrames_preserves (g : Game)
    (hce : ∀ f ∈ g.continuations.toList, f = {}) :
    let g' := g.popEmptyTopContinuationFrames
    batchStableFields g' = { batchStableFields g with continuations := g'.continuations } ∧
    (∀ f ∈ g'.continuations.toList, f = {}) ∧
    g'.objects = g.objects ∧
    g'.activeEffects = g.activeEffects ∧
    g'.waitingTriggers = g.waitingTriggers ∧
    g'.players = g.players :=
  popEmptyTopContinuationFramesAux_preserves _ g g.continuations.size hce

private theorem popEmptyContinuationFramesAux_preserves (g : Game) (fuel : Nat)
    (hce : ∀ f ∈ g.continuations.toList, f = {}) :
    let g' := g.popEmptyContinuationFramesAux fuel
    batchStableFields g' = { batchStableFields g with continuations := g'.continuations } ∧
    (∀ f ∈ g'.continuations.toList, f = {}) := by
  induction fuel generalizing g with
  | zero => exact ⟨rfl, hce⟩
  | succ n ih =>
    unfold popEmptyContinuationFramesAux
    split
    · split
      · split
        · have hpopBf := change_popContinuationFrame_batchStableFields g
          have hpopCont : (g.change .popContinuationFrame).continuations = g.continuations.pop :=
            congrArg BatchStableFields.continuations hpopBf
          have hpopCe : ∀ f ∈ (g.change .popContinuationFrame).continuations.toList, f = {} := by
            rw [hpopCont]
            exact conts_all_empty_pop hce
          rcases ih (g.change .popContinuationFrame) hpopCe with ⟨h1, h2⟩
          exact ⟨by rw [h1, hpopBf], h2⟩
        · exact ⟨rfl, hce⟩
      · exact ⟨rfl, hce⟩
    · exact ⟨rfl, hce⟩

private theorem newlyDeparted_empty_of_same_players (gBefore gAfter : Game)
    (hpl : gAfter.players = gBefore.players)
    (halign : PlayerSeatsAligned gBefore.players) :
    gAfter.players.foldl (fun acc pl =>
      if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
          !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
  rw [hpl, ← Array.foldl_toList]
  have hmemAll : ∀ pl ∈ gBefore.players.toList, gBefore.findPlayer? pl.id = some pl := by
    intro pl hmem
    have ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < gBefore.players.size := by simpa using hi
    have hget' : gBefore.players[i]'hi' = pl := by simpa using hget
    have hidx : pl.id.idx = i := by rw [← hget']; exact halign i hi'
    unfold findPlayer? HasPlayer playerOf
    have hlt : pl.id.idx < gBefore.players.size := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    simpa [hidx] using hget'
  have hfold : ∀ (ys : List Player),
      (∀ pl ∈ ys, gBefore.findPlayer? pl.id = some pl) →
      ys.foldl (fun acc pl =>
        if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
            !acc.contains pl.id then
          acc.push pl.id
        else acc) #[] = #[] := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons pl rest ih =>
      rw [List.foldl_cons]
      have hfp := hys pl (List.mem_cons_self ..)
      have hcond : (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
          !(#[] : Array PlayerId).contains pl.id) = false := by
        rw [hfp]
        cases hltg : pl.leftTheGame <;> simp [hltg]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hys x (List.mem_cons_of_mem _ hx))
  exact hfold gBefore.players.toList hmemAll

private theorem finishRunUntilIdleOrPromptWith_of_no_prop
    (gStep1 : Game) (drain : TrampolineDrain) (prevBase : Option Nat) (preTasks : Array TaskFrame)
    (h0Over : ({ gStep1.popStopDepth with taskInsertBase := prevBase.map (remapTaskInsertBase preTasks gStep1.tasks) } : Game).over = false)
    (h0Pend : ({ gStep1.popStopDepth with taskInsertBase := prevBase.map (remapTaskInsertBase preTasks gStep1.tasks) } : Game).pending = .none)
    (h0Rand : ({ gStep1.popStopDepth with taskInsertBase := prevBase.map (remapTaskInsertBase preTasks gStep1.tasks) } : Game).afterRandom = .none)
    (hpopProp : ({ gStep1.popStopDepth with taskInsertBase := prevBase.map (remapTaskInsertBase preTasks gStep1.tasks) } : Game).popEmptyContinuationFrames.proposedSpell = none) :
    let gP : Game := { gStep1.popStopDepth with taskInsertBase := prevBase.map (remapTaskInsertBase preTasks gStep1.tasks) }
    finishRunUntilIdleOrPromptWith gStep1 drain prevBase preTasks =
      if (gStep1.activeStopDepth != 0 || gP.suppressInteractiveReplay) then gP
      else gP.popEmptyContinuationFrames.flushPendingPfeCheck
        (keepStillPlayable := gP.popEmptyContinuationFrames.hasPendingPfeWork) := by
  intro gP
  have hpeq : (Pending.none == Pending.none) = true := rfl
  have hreq : (AfterRandom.none == AfterRandom.none) = true := rfl
  have htasks : gStep1.popStopDepth.tasks = gStep1.tasks := rfl
  unfold finishRunUntilIdleOrPromptWith
  dsimp only at h0Pend ⊢
  rw [htasks]
  split
  · simp only [gP]
  · simp only [gP, h0Over, h0Pend, h0Rand, hpeq, hreq, Bool.not_false, Bool.and_true,
      ↓reduceIte, hpopProp, Option.any_none, Bool.and_false, Bool.false_eq_true]

/-- CR 115.8: Executing `finishResolutionChoice` on an `AfterSbaPriorityReady`
state drives the real trampoline (`stepReceivePriority p .afterSba` →
`popEmptyContinuationFrames` → `flushPendingPfeCheck`), preserving
`StackModesPreserved`, exact `stack`, and leaving `pending = .none`. -/
theorem finishResolutionChoice_afterSba_preserves_modes (g : Game) (p : PlayerId)
    (hready : AfterSbaPriorityReady g p) :
    StackModesPreserved g g.finishResolutionChoice ∧
    g.finishResolutionChoice.stack = g.stack ∧
    g.finishResolutionChoice.pending = .none := by
  have htf : g.topFrame = {} := topFrame_of_conts_all_empty g hready.conts_all_empty
  have hrand : g.afterRandom = .none := by unfold afterRandom; rw [htf]
  have hexile : g.pendingMayCastFromExile = none := by unfold pendingMayCastFromExile; rw [htf]
  have hfcop : g.pendingFreeCopies = none := by unfold pendingFreeCopies; rw [htf]
  have hcontsAny : g.continuations.any (· != {}) = false :=
    conts_any_ne_empty_false hready.conts_all_empty
  have hco : g.hasControlOwner = true := by
    unfold hasControlOwner
    rw [hready.tasks_eq, ← Array.any_toList]
    rfl
  have hens : g.ensureControlOwner ((g.queuedPriorityRecipient?).getD g.activePlayer) = g := by
    unfold ensureControlOwner
    simp [hready.over_false, hco]
  have hpendNe : (Pending.none != Pending.none) = false := rfl
  have hrandNe : (AfterRandom.none != AfterRandom.none) = false := rfl
  have hfinishEq : g.finishResolutionChoice = g.runUntilIdleOrPrompt 0 := by
    unfold finishResolutionChoice
    simp only [hready.over_false, hready.pending_none, hready.proposed_none, hpendNe, hrandNe,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hens,
      hcontsAny, Option.isNone_none, hexile, hfcop, Bool.or_false, Bool.and_false, hrand]
  rw [hfinishEq]
  let g0 : Game := { g with taskInsertBase := none }
  let g0s : Game := g0.pushStopDepth 0
  have hg0s_bf : batchStableFields g0s = { batchStableFields g with taskStopDepths := #[0] } := by
    have hsd : g0.taskStopDepths.push (max g0.activeStopDepth (min 0 g0.tasks.size)) = #[0] := by
      unfold g0 activeStopDepth
      simp [hready.stops_empty]
    unfold g0s pushStopDepth batchStableFields
    dsimp only
    exact congrArg (fun sd =>
      ({ stack := g.stack, objViews := g.objects.map objModalView, objIndex := objIndexView g.stateIndex,
         over := g.over, pending := g.pending, proposedSpell := g.proposedSpell,
         tasks := g.tasks, continuations := g.continuations,
         taskStopDepths := sd, playersSize := g.players.size } : BatchStableFields)) hsd
  have hg0s_ce : ∀ f ∈ g0s.continuations.toList, f = {} := hready.conts_all_empty
  let gTop : Game := g0s.popEmptyTopContinuationFrames
  have hgTop_pr := popEmptyTopContinuationFrames_preserves g0s hg0s_ce
  dsimp only at hgTop_pr
  have hgTop_bf : batchStableFields gTop =
      { batchStableFields g with taskStopDepths := #[0], continuations := gTop.continuations } := by
    change batchStableFields g0s.popEmptyTopContinuationFrames = _
    rw [hgTop_pr.1, hg0s_bf]
  have hgTop_ce : ∀ f ∈ gTop.continuations.toList, f = {} := hgTop_pr.2.1
  let gPop : Game := gTop.change .popTask
  have hgPop_bf : batchStableFields gPop =
      { batchStableFields g with tasks := #[], taskStopDepths := #[0], continuations := gTop.continuations } := by
    have h1 := change_popTask_batchStableFields gTop
    have htasks : gTop.tasks = #[.driver (.receivePriority p .afterSba)] :=
      (congrArg BatchStableFields.tasks hgTop_bf).trans hready.tasks_eq
    have hsd : gTop.taskStopDepths = #[0] := congrArg BatchStableFields.taskStopDepths hgTop_bf
    have hpop : gTop.tasks.pop = #[] := by rw [htasks]; rfl
    have hmap : (#[0] : Array Nat).map (min · (#[] : Array TaskFrame).size) = #[0] := by simp
    rw [hpop, hsd, hmap, hgTop_bf] at h1
    exact h1
  let gScope : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hgScope_bf : batchStableFields gScope = batchStableFields gPop := rfl
  have hgScope_objs : gScope.objects = g.objects := by
    have hpopObj : gPop.objects = gTop.objects := by
      unfold gPop change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange,
        updatePhasedOutTracking, pushEvent]
      rfl
    exact hpopObj.trans hgTop_pr.2.2.1
  have hgScope_ae : gScope.activeEffects = g.activeEffects := by
    have hpopAe : gPop.activeEffects = gTop.activeEffects := by
      unfold gPop change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.activeEffects) (fun _ _ _ _ _ _ _ => rfl)]
      rfl
    exact hpopAe.trans hgTop_pr.2.2.2.1
  have hgScope_wait : gScope.waitingTriggers = #[] := by
    have hpopW : gPop.waitingTriggers = gTop.waitingTriggers := by
      unfold gPop change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.waitingTriggers) (fun _ _ _ _ _ _ _ => rfl)]
      rfl
    exact (hpopW.trans hgTop_pr.2.2.2.2.1).trans hready.waiting_empty
  have hgScope_players : gScope.players = g.players := by
    have hpopP : gPop.players = gTop.players := by
      unfold gPop change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.players) (fun _ _ _ _ _ _ _ => rfl)]
      rfl
    exact hpopP.trans hgTop_pr.2.2.2.2.2
  have hgScope_trig : gScope.triggerNeedingTargets = none := by
    have hpres : StackModesPreserved g gScope :=
      StackModesPreserved.of_fields
        (congrArg BatchStableFields.stack (hgScope_bf.trans hgPop_bf)).symm
        (congrArg BatchStableFields.objViews (hgScope_bf.trans hgPop_bf)).symm
        (congrArg BatchStableFields.objIndex (hgScope_bf.trans hgPop_bf)).symm
    have hstkEq : gScope.stack = g.stack :=
      congrArg BatchStableFields.stack (hgScope_bf.trans hgPop_bf)
    unfold triggerNeedingTargets
    rw [hstkEq, ← Array.find?_toList]
    have hnone := hready.no_trig_targets
    unfold triggerNeedingTargets at hnone
    rw [← Array.find?_toList] at hnone
    rw [List.find?_eq_none] at hnone ⊢
    intro e he
    have h1 := hnone e he
    have hv := hpres.findObject?_view e.objectId
    cases hf1 : g.findObject? e.objectId with
    | none =>
      rw [hf1] at hv
      cases hf2 : gScope.findObject? e.objectId with
      | none => simp
      | some o2 => rw [hf2] at hv; simp at hv
    | some o1 =>
      rw [hf1] at hv h1
      cases hf2 : gScope.findObject? e.objectId with
      | none => rw [hf2] at hv; simp at hv
      | some o2 =>
        rw [hf2] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        have hae : o1.abilityEffect = o2.abilityEffect := congrArg ObjModalView.abilityEffect hv
        have hta : o1.triggeredAbility = o2.triggeredAbility := congrArg ObjModalView.triggeredAbility hv
        simpa [← hae, ← hta] using h1
  have hgScope_qt : gScope.queueStateTriggers = gScope :=
    queueStateTriggers_eq_self_of_no_bf_triggers gScope (fun o ho =>
      hready.no_bf_triggers gScope o hgScope_objs hgScope_ae
        (congrArg BatchStableFields.objIndex (hgScope_bf.trans hgPop_bf)) ho)
  have hgScope_next : gScope.nextTriggerStackingPlayer? = none := by
    unfold nextTriggerStackingPlayer? currentTriggerBatch waitingTriggersPart
    rw [hgScope_wait, ← Array.find?_toList, List.find?_eq_none]
    intro _ _
    simp
  have hoverS : gScope.over = false :=
    (congrArg BatchStableFields.over (hgScope_bf.trans hgPop_bf)).trans hready.over_false
  have hpendS : gScope.pending = .none :=
    (congrArg BatchStableFields.pending (hgScope_bf.trans hgPop_bf)).trans hready.pending_none
  have hrandS : gScope.afterRandom = .none := by
    have hcont : gScope.continuations = gTop.continuations :=
      congrArg BatchStableFields.continuations (hgScope_bf.trans hgPop_bf)
    have hce : ∀ f ∈ gScope.continuations.toList, f = {} := by
      rw [hcont]; exact hgTop_ce
    unfold afterRandom; rw [topFrame_of_conts_all_empty gScope hce]
  have hstageEq : (PriorityStage.afterSba == PriorityStage.afterSba) = true := rfl
  let gAfterPrio : Game := gScope.changes #[.priority (gScope.priorityInstead p), .consecutivePasses 0]
  have hstepPrio : gScope.stepReceivePriority p .afterSba = gAfterPrio := by
    unfold stepReceivePriority
    simp only [hoverS, hpendS, hrandS, hpendNe, hrandNe, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, hgScope_qt, hgScope_trig, Option.isSome_none, hgScope_next,
      hgScope_wait, Array.isEmpty_empty, hstageEq, gAfterPrio]
  have hgAfterPrio_bf : batchStableFields gAfterPrio =
      { batchStableFields g with tasks := #[], taskStopDepths := #[0], continuations := gTop.continuations } := by
    unfold gAfterPrio changes
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [change_consecutivePasses_batchStableFields, change_priority_batchStableFields]
    exact hgScope_bf.trans hgPop_bf
  have hgAfterPrio_players : gAfterPrio.players = g.players := by
    have hprioPl : ∀ (st : Game) (q : PlayerId), (st.change (.priority q)).players = st.players := by
      intro st q
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.players) (fun _ _ _ _ _ _ _ => rfl)]
      rfl
    have hpassPl : ∀ (st : Game) (n : Nat), (st.change (.consecutivePasses n)).players = st.players := by
      intro st n
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.players) (fun _ _ _ _ _ _ _ => rfl)]
      rfl
    unfold gAfterPrio changes
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hpassPl, hprioPl]
    exact hgScope_players
  let gStep1 : Game :=
    { gAfterPrio with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gAfterPrio.tasks) }
  have hgStep1_bf : batchStableFields gStep1 =
      { batchStableFields g with tasks := #[], taskStopDepths := #[0], continuations := gTop.continuations } := hgAfterPrio_bf
  have hdep : gStep1.players.foldl (fun acc pl =>
      if pl.leftTheGame && !(g0s.findPlayer? pl.id).any (·.leftTheGame) &&
          !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players g0s gStep1 hgAfterPrio_players hready.players_aligned
  have hstep1 : ∀ drain, stepTrampolineOnceWith g0s drain = (gStep1, false) := by
    intro drain
    have h0sOver : g0s.over = false :=
      (congrArg BatchStableFields.over hg0s_bf).trans hready.over_false
    have h0sPend : g0s.pending = .none :=
      (congrArg BatchStableFields.pending hg0s_bf).trans hready.pending_none
    have h0sRand : g0s.afterRandom = .none := by
      unfold afterRandom; rw [topFrame_of_conts_all_empty g0s hg0s_ce]
    have h0sTasks : g0s.tasks = #[.driver (.receivePriority p .afterSba)] :=
      (congrArg BatchStableFields.tasks hg0s_bf).trans hready.tasks_eq
    have h0sStop : g0s.activeStopDepth = 0 := by
      unfold activeStopDepth
      have hsd : g0s.taskStopDepths = #[0] := congrArg BatchStableFields.taskStopDepths hg0s_bf
      rw [hsd]
      rfl
    have hback : (#[TaskFrame.driver (.receivePriority p .afterSba)] : Array TaskFrame).back? =
        some (.driver (.receivePriority p .afterSba)) := rfl
    unfold stepTrampolineOnceWith
    simp only [h0sOver, h0sPend, h0sRand, h0sTasks, h0sStop, hpendNe, hrandNe, Bool.false_or,
      Array.size_singleton, Nat.not_le.mpr Nat.zero_lt_one, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hback]
    unfold withFreshTaskScope
    dsimp only [stepTaskFrameWith]
    have hstep1Body :
        ({ gScope.stepReceivePriority p .afterSba with
            taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks (gScope.stepReceivePriority p .afterSba).tasks) }) =
          gStep1 := by
      rw [hstepPrio]
    suffices haux : ∀ (gCur : Game), gCur = gStep1 →
        (let newlyDeparted := gCur.players.foldl (fun acc pl =>
            if pl.leftTheGame && !(g0s.findPlayer? pl.id).any (·.leftTheGame) &&
                !acc.contains pl.id then
              acc.push pl.id
            else acc) #[];
          (if newlyDeparted.isEmpty then gCur else gCur.appendDepartedManyToTasks newlyDeparted, false)) = (gStep1, false) by
      exact haux _ hstep1Body
    intro gCur hEq
    subst hEq
    dsimp only
    rw [hdep]
    rfl
  have hstep2 : ∀ drain, stepTrampolineOnceWith gStep1 drain = (gStep1, true) := by
    intro drain
    have h1Over : gStep1.over = false :=
      (congrArg BatchStableFields.over hgStep1_bf).trans hready.over_false
    have h1Tasks : gStep1.tasks = #[] :=
      congrArg BatchStableFields.tasks hgStep1_bf
    have h1Stop : gStep1.activeStopDepth = 0 := by
      unfold activeStopDepth
      have hsd : gStep1.taskStopDepths = #[0] := congrArg BatchStableFields.taskStopDepths hgStep1_bf
      rw [hsd]
      rfl
    unfold stepTrampolineOnceWith
    simp only [h1Over, h1Tasks, h1Stop, Array.size_empty, Nat.le_refl, Bool.false_eq_true,
      decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
  unfold runUntilIdleOrPrompt
  dsimp only
  have hloop24 : ∀ drain, runTrampolineLoopFuelWith g0s drain 24 = (gStep1, true) := by
    intro drain
    unfold runTrampolineLoopFuelWith
    rw [hstep1 drain]
    dsimp only
    unfold runTrampolineLoopFuelWith
    rw [hstep2 drain]
    rfl
  rw [hloop24]
  simp only [↓reduceIte]
  let gPoppedStop : Game :=
    { gStep1.popStopDepth with
      taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gStep1.tasks) }
  have hgPoppedStop_bf : batchStableFields gPoppedStop =
      { batchStableFields g with tasks := #[], taskStopDepths := #[], continuations := gTop.continuations } := by
    have hst := hgStep1_bf
    have hsd : gStep1.taskStopDepths = #[0] := congrArg BatchStableFields.taskStopDepths hst
    have hpopSd : gStep1.taskStopDepths.pop = #[] := by rw [hsd]; rfl
    unfold gPoppedStop popStopDepth batchStableFields
    unfold batchStableFields at hst
    have h1 := congrArg BatchStableFields.stack hst
    have h2 := congrArg BatchStableFields.objViews hst
    have h3 := congrArg BatchStableFields.objIndex hst
    have h4 := congrArg BatchStableFields.over hst
    have h5 := congrArg BatchStableFields.pending hst
    have h6 := congrArg BatchStableFields.proposedSpell hst
    have h8 := congrArg BatchStableFields.tasks hst
    have h9 := congrArg BatchStableFields.continuations hst
    have h13 := congrArg BatchStableFields.playersSize hst
    dsimp only [over] at h1 h2 h3 h4 h5 h6 h8 h9 h13 ⊢
    rw [h1, h2, h3, h4, h5, h6, h8, h9, hpopSd, h13]
  have hpres0 : StackModesPreserved g gPoppedStop :=
    StackModesPreserved.of_fields
      (congrArg BatchStableFields.stack hgPoppedStop_bf).symm
      (congrArg BatchStableFields.objViews hgPoppedStop_bf).symm
      (congrArg BatchStableFields.objIndex hgPoppedStop_bf).symm
  have hstk0 : gPoppedStop.stack = g.stack :=
    congrArg BatchStableFields.stack hgPoppedStop_bf
  have hpend0 : gPoppedStop.pending = .none :=
    (congrArg BatchStableFields.pending hgPoppedStop_bf).trans hready.pending_none
  have hcont0 : gPoppedStop.continuations = gTop.continuations :=
    congrArg BatchStableFields.continuations hgPoppedStop_bf
  have hce0 : ∀ f ∈ gPoppedStop.continuations.toList, f = {} := by
    rw [hcont0]; exact hgTop_ce
  have hpop := popEmptyContinuationFramesAux_preserves gPoppedStop gPoppedStop.continuations.size hce0
  dsimp only at hpop
  have hpopBf : batchStableFields gPoppedStop.popEmptyContinuationFrames =
      { batchStableFields gPoppedStop with
        continuations := gPoppedStop.popEmptyContinuationFrames.continuations } := hpop.1
  have hpopPend : gPoppedStop.popEmptyContinuationFrames.pending = .none :=
    (congrArg BatchStableFields.pending hpopBf).trans hpend0
  have hpopProp : gPoppedStop.popEmptyContinuationFrames.proposedSpell = none :=
    (congrArg BatchStableFields.proposedSpell hpopBf).trans
      ((congrArg BatchStableFields.proposedSpell hgPoppedStop_bf).trans hready.proposed_none)
  have h0Over : gPoppedStop.over = false :=
    (congrArg BatchStableFields.over hgPoppedStop_bf).trans hready.over_false
  have h0Rand : gPoppedStop.afterRandom = .none := by
    unfold afterRandom; rw [topFrame_of_conts_all_empty _ hce0]
  rw [finishRunUntilIdleOrPromptWith_of_no_prop gStep1 _ g.taskInsertBase g.tasks h0Over hpend0 h0Rand hpopProp]
  dsimp only
  split
  · exact ⟨hpres0, hstk0, hpend0⟩
  · have hfl := flushPendingPfeCheck_batchStableFields gPoppedStop.popEmptyContinuationFrames
      gPoppedStop.popEmptyContinuationFrames.hasPendingPfeWork
    have hpopPres : StackModesPreserved gPoppedStop gPoppedStop.popEmptyContinuationFrames :=
      StackModesPreserved.of_fields
        (congrArg BatchStableFields.stack hpopBf).symm
        (congrArg BatchStableFields.objViews hpopBf).symm
        (congrArg BatchStableFields.objIndex hpopBf).symm
    exact ⟨(hpres0.trans hpopPres).trans (StackModesPreserved.of_batchStableFields hfl.symm),
      (congrArg BatchStableFields.stack hfl).trans ((congrArg BatchStableFields.stack hpopBf).trans hstk0),
      (congrArg BatchStableFields.pending hfl).trans hpopPend⟩

private theorem retargetSingleTarget_ok_preserves_modes_step (g g' : Game) (p : PlayerId)
    (targets : Array ObjectId) (c : ObjectId) (slotIdx : Nat) (baseStaged : Array Target)
    (strictErrors mustChange : Bool) (answer : ChoiceAnswer) (missingErr : String)
    (hres :
      ((do
        let some t := retargetAnswerToTarget? g answer | throw missingErr
        match g.findObject? c, g.stackEntry? c with
        | some obj, some e =>
          if slotIdx >= e.targets.size then
            let g := if strictErrors && !mustChange then g else g.logMsg "That target stays unchanged"
            return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
          let spec := g.targetSpecOf obj
          let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == Zone.stack then some obj.id else none)
          let selfStackId := if obj.zone == Zone.stack then some obj.id else none
          let totalPos := e.targets.size + e.skippedOptionalSlots.size
          let posIndices : Array Nat :=
            if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
            else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
          let actualPos := posIndices[slotIdx]?.getD slotIdx
          let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
          let effCtrl := (g.controllerOf obj).getD e.controller
          let slotLegal := (g.legalTargetsForSlot effCtrl (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots).contains t
          if !slotLegal then
            if strictErrors then throw "Illegal target (CR 601.2c)"
            else
              let g := g.logMsg "That target stays unchanged"
              return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
          if mustChange && e.targets[slotIdx]? == some t &&
              hasAlternateLegalTargetForSlot g c slotIdx baseStaged then
            throw "Must choose a different legal target (CR 115.7a)"
          let nextStaged := baseStaged.setIfInBounds slotIdx t
          if slotIdx + 1 >= e.targets.size &&
              !g.validTargetArrayForEntry e obj spec nextStaged (allowUnchangedIllegal := true) then
            if strictErrors then throw "Illegal target (CR 601.2c)"
            else
              let g := g.logMsg "That target stays unchanged"
              return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
          let g :=
            if strictErrors && !mustChange then
              g.logMsg s!"{g.playerName p} chooses {g.targetLogName t} as the copy's new target"
            else g
          return advanceRetarget g p targets slotIdx e.targets.size nextStaged strictErrors mustChange
        | _, _ =>
          if strictErrors && !mustChange then throw "The copy left the stack"
          else return (g.logMsg "The spell is no longer on the stack").finishResolutionChoice) : Except String Game) = .ok g') :
    StackModesPreserved g g' ∨
      ∃ gMid, g' = gMid.finishResolutionChoice ∧ StackModesPreserved g gMid := by
  have hlift : ∀ (g1 : Game), StackModesPreserved g g1 →
      ∀ (g2 : Game), (StackModesPreserved g1 g2 ∨ ∃ gMid, g2 = gMid.finishResolutionChoice ∧ StackModesPreserved g1 gMid) →
      StackModesPreserved g g2 ∨ ∃ gMid, g2 = gMid.finishResolutionChoice ∧ StackModesPreserved g gMid := by
    intro g1 h01 g2 h12
    rcases h12 with h12 | ⟨gMid, hfin, h1m⟩
    · exact Or.inl (h01.trans h12)
    · exact Or.inr ⟨gMid, hfin, h01.trans h1m⟩
  cases ht : retargetAnswerToTarget? g answer with
  | none => rw [ht] at hres; cases hres
  | some t =>
    rw [ht] at hres
    cases hobj : g.findObject? c with
    | none =>
      rw [hobj] at hres
      dsimp only at hres
      by_cases hsm : strictErrors && !mustChange
      · simp only [hsm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres
        cases hres
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hres
        injection hres with heq; subst heq
        exact Or.inr ⟨g.logMsg "The spell is no longer on the stack", rfl, logMsg_preserves_modes g _⟩
    | some obj =>
      cases hse : g.stackEntry? c with
      | none =>
        rw [hobj, hse] at hres
        dsimp only at hres
        by_cases hsm : strictErrors && !mustChange
        · simp only [hsm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres
          cases hres
        · simp only [hsm, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hres
          injection hres with heq; subst heq
          exact Or.inr ⟨g.logMsg "The spell is no longer on the stack", rfl, logMsg_preserves_modes g _⟩
      | some e =>
        rw [hobj, hse] at hres
        dsimp only at hres
        by_cases hge : slotIdx ≥ e.targets.size
        · simp only [hge, ↓reduceIte, pure, Except.pure] at hres
          injection hres with heq; subst heq
          by_cases hsm : strictErrors && !mustChange
          · simp only [hsm, ↓reduceIte]
            exact advanceRetarget_preserves_modes_step g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
            exact hlift _ (logMsg_preserves_modes g _) _
              (advanceRetarget_preserves_modes_step _ p targets slotIdx e.targets.size baseStaged strictErrors mustChange)
        · simp only [hge, ↓reduceIte] at hres
          cases hleg : (g.legalTargetsForSlot ((g.controllerOf obj).getD e.controller)
            ((g.targetSpecOf obj).slotAtPos
              ((if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
                else ((List.range (e.targets.size + e.skippedOptionalSlots.size)).filter
                  (fun s => !e.skippedOptionalSlots.contains s)).toArray)[slotIdx]?.getD slotIdx))
            (obj.sourceId.orElse (fun _ => if obj.zone == Zone.stack then some obj.id else none))
            (if obj.zone == Zone.stack then some obj.id else none)
            (Game.targetSlotsForPosIndices (g.targetSpecOf obj)
              (if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
                else ((List.range (e.targets.size + e.skippedOptionalSlots.size)).filter
                  (fun s => !e.skippedOptionalSlots.contains s)).toArray)
              baseStaged)).contains t with
          | false =>
            simp only [hleg, Bool.not_false, ↓reduceIte] at hres
            cases strictErrors with
            | true =>
              simp only [↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres
              cases hres
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hres
              injection hres with heq; subst heq
              exact hlift _ (logMsg_preserves_modes g _) _
                (advanceRetarget_preserves_modes_step _ p targets slotIdx e.targets.size baseStaged false mustChange)
          | true =>
            simp only [hleg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
            cases hmc : (mustChange && e.targets[slotIdx]? == some t &&
                hasAlternateLegalTargetForSlot g c slotIdx baseStaged) with
            | true =>
              simp only [hmc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres
              cases hres
            | false =>
              simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hres
              cases hval : (decide (slotIdx + 1 ≥ e.targets.size) &&
                  !g.validTargetArrayForEntry e obj (g.targetSpecOf obj) (baseStaged.setIfInBounds slotIdx t) true) with
              | true =>
                simp only [hval, ↓reduceIte] at hres
                cases strictErrors with
                | true =>
                  simp only [↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres
                  cases hres
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hres
                  injection hres with heq; subst heq
                  exact hlift _ (logMsg_preserves_modes g _) _
                    (advanceRetarget_preserves_modes_step _ p targets slotIdx e.targets.size baseStaged false mustChange)
              | false =>
                simp only [hval, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hres
                injection hres with heq; subst heq
                cases hsm : strictErrors && !mustChange with
                | true =>
                  simp only [↓reduceIte]
                  exact hlift _ (logMsg_preserves_modes g _) _
                    (advanceRetarget_preserves_modes_step _ p targets slotIdx e.targets.size _ strictErrors mustChange)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact advanceRetarget_preserves_modes_step g p targets slotIdx e.targets.size _ strictErrors mustChange

/-- CR 115.8: Unconditionally (for ANY game state, ANY `ChoiceAnswer`, and ANY
`strictErrors`/`mustChange` flags), every accepted call to
`retargetStackObjectAtSlot` preserves every stack entry's `chosenMode` and
`extraModes` and every object's `abilityEffect` and `triggeredAbility` (either
directly on multi-slot / multi-object continuation, or up to the trailing
`finishResolutionChoice` call). -/
theorem retargetStackObjectAtSlot_ok_preserves_modes_step (g g' : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (answer : ChoiceAnswer)
    (hok : retargetStackObjectAtSlot g p targets slotIdx staged strictErrors answer mustChange = .ok g') :
    StackModesPreserved g g' ∨
      ∃ gMid, g' = gMid.finishResolutionChoice ∧ StackModesPreserved g gMid := by
  unfold retargetStackObjectAtSlot at hok
  cases h0 : targets[0]? with
  | none =>
    simp only [h0, pure, Except.pure] at hok
    injection hok with heq; subst heq
    exact Or.inr ⟨g, rfl, StackModesPreserved.refl g⟩
  | some c =>
    simp only [h0] at hok
    cases answer with
    | decline =>
      dsimp only at hok
      cases hmc : (mustChange && hasAlternateLegalTargetForSlot g c slotIdx
          (if staged.isEmpty then ((g.stackEntry? c).map (·.targets)).getD #[] else staged)) with
      | true =>
        simp only [hmc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
        cases hok
      | false =>
        simp only [hmc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hok
        injection hok with heq; subst heq
        exact advanceRetarget_preserves_modes_step g p targets slotIdx _ _ strictErrors mustChange
    | objects ids =>
      dsimp only at hok
      cases hbulk : (strictErrors && !mustChange && (slotIdx == 0) && decide (ids.size > 1)) with
      | true =>
        simp only [hbulk, ↓reduceIte] at hok
        cases hobj : g.findObject? c with
        | none => rw [hobj] at hok; cases hok
        | some obj =>
          cases hse : g.stackEntry? c with
          | none => rw [hobj, hse] at hok; cases hok
          | some e =>
            rw [hobj, hse] at hok
            dsimp only at hok
            cases hsz : (ids.size != e.targets.size) with
            | true =>
              simp only [hsz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
              cases hok
            | false =>
              simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hok
              dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
              split at hok
              · cases hok
              · split at hok
                · injection hok with heq; subst heq
                  exact Or.inr ⟨_, rfl,
                    (setStackEntryTargets_preserves_modes g c _ e.dividedDamage).trans
                      (logMsg_preserves_modes _ _)⟩
                · injection hok with heq; subst heq
                  exact Or.inl (((setStackEntryTargets_preserves_modes g c _ e.dividedDamage).trans
                    (logMsg_preserves_modes _ _)).trans (change_pending_preserves_modes _ _))
      | false =>
        simp only [hbulk, Bool.false_eq_true, ↓reduceIte] at hok
        exact retargetSingleTarget_ok_preserves_modes_step g g' p targets c slotIdx _ strictErrors mustChange (.objects ids) _ hok
    | mode idx =>
      exact retargetSingleTarget_ok_preserves_modes_step g g' p targets c slotIdx _ strictErrors mustChange (.mode idx) _ hok
    | accept | name _ | discard _ =>
      simp [throw, throwThe, MonadExceptOf.throw] at hok

/-- CR 115.8: Under `strictErrors = true`, supplying a single target `t` (via
`.objects #[id]` or `.mode idx`) that is NOT in `legalTargetsForSlot` for the
already-chosen mode's `g.targetSpecOf obj` is rejected with
`"Illegal target (CR 601.2c)"`, even if `t` would be legal for a different mode. -/
theorem retargetStackObjectAtSlot_illegal_for_chosen_mode_strict_error
    (g : Game) (p : PlayerId) (targets : Array ObjectId) (c : ObjectId)
    (slotIdx : Nat) (staged : Array Target) (mustChange : Bool)
    (answer : ChoiceAnswer) (t : Target) (obj : GameObject) (e : StackEntry)
    (h0 : targets[0]? = some c)
    (hsingle : match answer with | .mode _ => True | .objects ids => ids.size ≤ 1 | _ => False)
    (hans : retargetAnswerToTarget? g answer = some t)
    (hobj : g.findObject? c = some obj)
    (hse : g.stackEntry? c = some e)
    (hslot : slotIdx < e.targets.size)
    (hillegal :
      let baseStaged := if staged.isEmpty then e.targets else staged
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
      let effCtrl := (g.controllerOf obj).getD e.controller
      (g.legalTargetsForSlot effCtrl (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots).contains t = false) :
    retargetStackObjectAtSlot g p targets slotIdx staged true answer mustChange =
      .error "Illegal target (CR 601.2c)" := by
  have hnotGe : ¬ slotIdx ≥ e.targets.size := Nat.not_le.mpr hslot
  unfold retargetStackObjectAtSlot
  cases answer with
  | mode idx =>
    simp only [h0, hans, hobj, hse, hnotGe, ↓reduceIte, Option.map_some, Option.getD_some,
      hillegal, Bool.not_false]
    rfl
  | objects ids =>
    have hle : ¬ ids.size > 1 := Nat.not_lt.mpr hsingle
    have hdecF : decide (ids.size > 1) = false := decide_eq_false hle
    simp only [h0, hdecF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hans, hobj, hse, hnotGe,
      Option.map_some, Option.getD_some, hillegal, Bool.not_false]
    rfl
  | decline | accept | name _ | discard _ => cases hsingle

/-- CR 115.8: Under `strictErrors = false` (lenient spell retargeting), supplying
a target `t` that is illegal for the already-chosen mode's `g.targetSpecOf obj`
leaves the staged targets untouched (`"That target stays unchanged"`) and
preserves both the spell/ability's modes and its original targets. -/
theorem retargetStackObjectAtSlot_illegal_for_chosen_mode_lenient_unchanged
    (g : Game) (p : PlayerId) (targets : Array ObjectId) (c : ObjectId)
    (slotIdx : Nat) (staged : Array Target) (mustChange : Bool)
    (answer : ChoiceAnswer) (t : Target) (obj : GameObject) (e : StackEntry)
    (h0 : targets[0]? = some c)
    (hsingle : match answer with | .mode _ => True | .objects _ => True | _ => False)
    (hans : retargetAnswerToTarget? g answer = some t)
    (hobj : g.findObject? c = some obj)
    (hse : g.stackEntry? c = some e)
    (hslot : slotIdx < e.targets.size)
    (hillegal :
      let baseStaged := if staged.isEmpty then e.targets else staged
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
      let effCtrl := (g.controllerOf obj).getD e.controller
      (g.legalTargetsForSlot effCtrl (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots).contains t = false) :
    retargetStackObjectAtSlot g p targets slotIdx staged false answer mustChange =
      .ok (advanceRetarget (g.logMsg "That target stays unchanged") p targets slotIdx
        e.targets.size (if staged.isEmpty then e.targets else staged) false mustChange) := by
  have hnotGe : ¬ slotIdx ≥ e.targets.size := Nat.not_le.mpr hslot
  unfold retargetStackObjectAtSlot
  cases answer with
  | mode idx =>
    simp only [h0, hans, hobj, hse, hnotGe, ↓reduceIte, Option.map_some, Option.getD_some,
      hillegal, Bool.not_false, Bool.false_eq_true, pure, Except.pure]
  | objects ids =>
    simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hans, hobj, hse, hnotGe,
      Option.map_some, Option.getD_some, hillegal, Bool.not_false, pure, Except.pure]
  | decline | accept | name _ | discard _ => cases hsingle

/-- CR 115.8: Sending `.mode idx` to `retargetStackObjectAtSlot` with
`idx ≥ g.players.size` is always rejected (it never selects a mode index). -/
theorem retargetStackObjectAtSlot_mode_ge_players_error
    (g : Game) (p : PlayerId) (targets : Array ObjectId) (c : ObjectId)
    (slotIdx : Nat) (staged : Array Target) (strictErrors mustChange : Bool) (idx : Nat)
    (h0 : targets[0]? = some c)
    (hge : g.players.size ≤ idx) :
    retargetStackObjectAtSlot g p targets slotIdx staged strictErrors (.mode idx) mustChange =
      .error "Illegal target (CR 601.2c)" := by
  unfold retargetStackObjectAtSlot
  simp only [h0, retargetAnswerToTarget?_mode_ge g idx hge]
  rfl

/-- CR 115.8: `retargetStackObjectAtSlot` rejects `.accept`, `.name`, and
`.discard` answers (no backdoor mode-switching answer exists). -/
theorem retargetStackObjectAtSlot_nonTarget_answer_error
    (g : Game) (p : PlayerId) (targets : Array ObjectId) (c : ObjectId)
    (slotIdx : Nat) (staged : Array Target) (strictErrors mustChange : Bool)
    (answer : ChoiceAnswer)
    (h0 : targets[0]? = some c)
    (hbad : match answer with | .accept | .name _ | .discard _ => True | _ => False) :
    (retargetStackObjectAtSlot g p targets slotIdx staged strictErrors answer mustChange).isOk = false := by
  unfold retargetStackObjectAtSlot
  cases answer with
  | accept | name _ | discard _ =>
    simp only [h0]
    rfl
  | decline | objects _ | mode _ => cases hbad

/-- CR 115.8: `canRetargetSpellToPermanent` on a live stack spell or ability
validates strictly against `g.targetSpecOf spellObj` (the already-chosen mode). -/
theorem canRetargetSpellToPermanent_live_stack_eq (g : Game) (e : StackEntry)
    (spellObj cand : GameObject)
    (hbf : cand.isOnBattlefield = true)
    (hpo : cand.status.phasedOut = false)
    (htgt : e.targets.isEmpty = false)
    (hfind : g.findObject? spellObj.id = some spellObj)
    (hzone : spellObj.zone = .stack)
    (hse : g.stackEntry? spellObj.id = some e) :
    g.canRetargetSpellToPermanent e spellObj cand =
      g.validTargetArrayForEntry { e with objectId := spellObj.id } spellObj
        (g.targetSpecOf spellObj) (Array.replicate e.targets.size (.permanent cand.id)) false := by
  have hzz : (Zone.stack == Zone.stack) = true := rfl
  unfold canRetargetSpellToPermanent
  simp [hbf, hpo, htgt, hfind, hzone, hzz, hse]

/-- CR 115.8: If `cand` fails `validTargetArrayForEntry` against the chosen mode's
`g.targetSpecOf spellObj` (even if it would be legal for a different mode),
`canRetargetSpellToPermanent` returns `false`. -/
theorem canRetargetSpellToPermanent_false_of_illegal_for_chosen_mode (g : Game)
    (e : StackEntry) (spellObj cand : GameObject)
    (hbf : cand.isOnBattlefield = true)
    (hpo : cand.status.phasedOut = false)
    (htgt : e.targets.isEmpty = false)
    (hfind : g.findObject? spellObj.id = some spellObj)
    (hzone : spellObj.zone = .stack)
    (hse : g.stackEntry? spellObj.id = some e)
    (hinv : g.validTargetArrayForEntry { e with objectId := spellObj.id } spellObj
      (g.targetSpecOf spellObj) (Array.replicate e.targets.size (.permanent cand.id)) false = false) :
    g.canRetargetSpellToPermanent e spellObj cand = false := by
  rw [canRetargetSpellToPermanent_live_stack_eq g e spellObj cand hbf hpo htgt hfind hzone hse]
  exact hinv

/-! ## Section 4: Player-Facing Action Boundary & Mode-Selection Lockout -/

/-- CR 115.8 / 601.2b: `Game.announceMode` always rejects once `g.pending` is not
`.chooseMode _`, including while `.retargetStackObjects` is open or when idle. -/
theorem announceMode_retarget_error (g : Game) (p q : PlayerId) (mode : Nat)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange)) :
    g.announceMode p mode = .error "Not time to choose a mode (CR 601.2b)" := by
  unfold announceMode
  rw [hpending]
  rfl

theorem announceMode_idle_error (g : Game) (p : PlayerId) (mode : Nat)
    (hpending : g.pending = .none) :
    g.announceMode p mode = .error "Not time to choose a mode (CR 601.2b)" := by
  unfold announceMode
  rw [hpending]
  rfl

private theorem withFreshTaskScopeM_ok_mr {ε : Type} (g g1 : Game) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .ok g1) :
    g.withFreshTaskScopeM f =
      .ok { g1 with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks g1.tasks) } := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind, pure, Except.pure]

private theorem withFreshTaskScopeM_error_mr {ε : Type} (g : Game) (e : ε) (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .error e) :
    g.withFreshTaskScopeM f = .error e := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind]

private theorem answerResolutionChoice_retarget_reduce (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.retargetStackObjects targets slotIdx staged strictErrors mustChange)) :
    g.answerResolutionChoice p answer =
      g.withFreshTaskScopeM (fun g0 =>
        let g1 := g0.change (.pending .none)
        retargetStackObjectAtSlot g1 p targets slotIdx staged strictErrors answer mustChange) := by
  unfold answerResolutionChoice
  rw [hpending]
  have hpne : (p != p) = false := by
    cases p with
    | mk n => change (!(n == n)) = false; simp
  simp only [hpne, Bool.false_eq_true, ↓reduceIte]

/-- CR 115.8: Wrong player cannot answer a `.retargetStackObjects` prompt. -/
theorem answerResolutionChoice_retarget_wrong_player_error (g : Game) (p q : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hne : p ≠ q) :
    g.answerResolutionChoice p answer = .error s!"Only {g.playerName q} may choose" := by
  have hpne : (p != q) = true := by
    cases p with
    | mk a =>
      cases q with
      | mk b =>
        have hne' : a ≠ b := fun h => hne (congrArg PlayerId.mk h)
        change (!(a == b)) = true
        simp [hne']
  unfold answerResolutionChoice
  rw [hpending]
  simp only [hpne, ↓reduceIte]
  rfl

/-- CR 115.8: Through `answerResolutionChoice`, every accepted retargeting answer
(`.objects`, `.mode`, `.decline`) unconditionally preserves every stack entry's
`chosenMode` and `extraModes` and every object's `abilityEffect` and
`triggeredAbility` (either directly on continuation, or up to the trailing
`finishResolutionChoice` call). -/
theorem answerResolutionChoice_retarget_ok_preserves_modes_step (g g' : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (answer : ChoiceAnswer)
    (hpending : g.pending = .resolutionChoice p (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hok : g.answerResolutionChoice p answer = .ok g') :
    StackModesPreserved g g' ∨
      ∃ gMid,
        g' = { gMid.finishResolutionChoice with
          taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gMid.finishResolutionChoice.tasks) } ∧
        StackModesPreserved g gMid := by
  rw [answerResolutionChoice_retarget_reduce g p targets slotIdx staged strictErrors mustChange answer hpending] at hok
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  cases hres : retargetStackObjectAtSlot g1 p targets slotIdx staged strictErrors answer mustChange with
  | error err =>
    rw [withFreshTaskScopeM_error_mr g err _ hres] at hok
    cases hok
  | ok g2 =>
    rw [withFreshTaskScopeM_ok_mr g g2 _ hres] at hok
    injection hok with heq
    subst heq
    have h0 : StackModesPreserved g g0 := StackModesPreserved.of_fields rfl rfl rfl
    have h01 : StackModesPreserved g g1 := h0.trans (change_pending_preserves_modes g0 .none)
    rcases retargetStackObjectAtSlot_ok_preserves_modes_step g1 g2 p targets slotIdx staged
      strictErrors mustChange answer hres with h12 | ⟨gMid, hg2Eq, h1m⟩
    · exact Or.inl ((h01.trans h12).trans (StackModesPreserved.of_fields rfl rfl rfl))
    · subst hg2Eq
      exact Or.inr ⟨gMid, rfl, h01.trans h1m⟩

/-- CR 115.8: During `.retargetStackObjects`, `applyActionFor` routes
`Action.chooseMode idx` to `answerResolutionChoice p (.mode idx)` (never
`announceMode`). -/
theorem applyActionFor_chooseMode_retarget_eq (g : Game) (p q : PlayerId) (idx : Nat)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange)) :
    g.applyActionFor p (.chooseMode idx) = g.answerResolutionChoice p (.mode idx) := by
  unfold applyActionFor
  rw [hpending]

theorem applyActionFor_choosePermanents_retarget_eq (g : Game) (p q : PlayerId)
    (ids : Array ObjectId) (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange)) :
    g.applyActionFor p (.choosePermanents ids) = g.answerResolutionChoice p (.objects ids) := by
  unfold applyActionFor
  rw [hpending]

theorem applyActionFor_decline_retarget_eq (g : Game) (p q : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange)) :
    g.applyActionFor p .decline = g.answerResolutionChoice p .decline := by
  unfold applyActionFor
  rw [hpending]

theorem applyActionFor_accept_retarget_error (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (c : ObjectId)
    (hpending : g.pending = .resolutionChoice p (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (h0 : targets[0]? = some c) :
    (g.applyActionFor p .accept).isOk = false := by
  have hact : g.applyActionFor p .accept = g.answerResolutionChoice p .accept := by
    unfold applyActionFor; rw [hpending]
  rw [hact, answerResolutionChoice_retarget_reduce g p targets slotIdx staged strictErrors mustChange .accept hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  have herr := retargetStackObjectAtSlot_nonTarget_answer_error g1 p targets c slotIdx staged
    strictErrors mustChange .accept h0 trivial
  cases hres : retargetStackObjectAtSlot g1 p targets slotIdx staged strictErrors .accept mustChange with
  | error e => rw [withFreshTaskScopeM_error_mr g e _ hres]; rfl
  | ok _ => rw [hres] at herr; exact Bool.noConfusion herr

theorem applyActionFor_chooseName_retarget_error (g : Game) (p : PlayerId) (nm : String)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool) (c : ObjectId)
    (hpending : g.pending = .resolutionChoice p (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (h0 : targets[0]? = some c) :
    (g.applyActionFor p (.chooseName nm)).isOk = false := by
  have hact : g.applyActionFor p (.chooseName nm) = g.answerResolutionChoice p (.name nm) := by
    unfold applyActionFor; rw [hpending]
  rw [hact, answerResolutionChoice_retarget_reduce g p targets slotIdx staged strictErrors mustChange (.name nm) hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  have herr := retargetStackObjectAtSlot_nonTarget_answer_error g1 p targets c slotIdx staged
    strictErrors mustChange (.name nm) h0 trivial
  cases hres : retargetStackObjectAtSlot g1 p targets slotIdx staged strictErrors (.name nm) mustChange with
  | error e => rw [withFreshTaskScopeM_error_mr g e _ hres]; rfl
  | ok _ => rw [hres] at herr; exact Bool.noConfusion herr

private theorem applyAction_retarget_reduce (g : Game) (caller q : PlayerId) (act : Action)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hnotSpecial : match act with | .concede | .supplyOrder _ | .supplyIndex _ => False | _ => True)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true) :
    g.applyAction caller act = g.applyActionFor q act := by
  have hraw : g.rawActor = some q := by
    unfold rawActor
    simp [hover, hpending, hlive]
  unfold applyAction
  cases act with
  | concede | supplyOrder _ | supplyIndex _ => cases hnotSpecial
  | _ => simp [hover, hraw, hdec, pure, Except.pure, bind, Except.bind]

/-- CR 115.8: Through top-level `Game.applyAction`, any accepted `.chooseMode idx`,
`.choosePermanents ids`, or `.decline` during `.retargetStackObjects`
unconditionally preserves every stack entry's `chosenMode` and `extraModes` and
every object's `abilityEffect` and `triggeredAbility` (either directly on
continuation, or up to the trailing `finishResolutionChoice` call). -/
theorem applyAction_retarget_ok_preserves_modes_step (g g' : Game) (caller q : PlayerId)
    (act : Action)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hact : match act with | .chooseMode _ | .choosePermanents _ | .decline => True | _ => False)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hok : g.applyAction caller act = .ok g') :
    StackModesPreserved g g' ∨
      ∃ gMid,
        g' = { gMid.finishResolutionChoice with
          taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gMid.finishResolutionChoice.tasks) } ∧
        StackModesPreserved g gMid := by
  cases act with
  | chooseMode idx =>
    rw [applyAction_retarget_reduce g caller q (.chooseMode idx) targets slotIdx staged strictErrors mustChange
      trivial hover hpending hlive hdec,
      applyActionFor_chooseMode_retarget_eq g q q idx targets slotIdx staged strictErrors mustChange hpending] at hok
    exact answerResolutionChoice_retarget_ok_preserves_modes_step g g' q targets slotIdx staged strictErrors mustChange (.mode idx)
      hpending hok
  | choosePermanents ids =>
    rw [applyAction_retarget_reduce g caller q (.choosePermanents ids) targets slotIdx staged strictErrors mustChange
      trivial hover hpending hlive hdec,
      applyActionFor_choosePermanents_retarget_eq g q q ids targets slotIdx staged strictErrors mustChange hpending] at hok
    exact answerResolutionChoice_retarget_ok_preserves_modes_step g g' q targets slotIdx staged strictErrors mustChange (.objects ids)
      hpending hok
  | decline =>
    rw [applyAction_retarget_reduce g caller q .decline targets slotIdx staged strictErrors mustChange
      trivial hover hpending hlive hdec,
      applyActionFor_decline_retarget_eq g q q targets slotIdx staged strictErrors mustChange hpending] at hok
    exact answerResolutionChoice_retarget_ok_preserves_modes_step g g' q targets slotIdx staged strictErrors mustChange .decline
      hpending hok
  | _ => cases hact

/-- CR 115.8: End-to-end corollary combining `applyAction_retarget_ok_preserves_modes_step`
with `finishResolutionChoice_afterSba_preserves_modes`: whenever an accepted
retargeting action through `Game.applyAction` either continues to another slot /
target object or finishes via an `AfterSbaPriorityReady` trampoline drain, the
post-action state `g'` satisfies `StackModesPreserved g g'`. -/
theorem applyAction_retarget_endToEnd_preserves_modes (g g' : Game) (caller q prio : PlayerId)
    (act : Action)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors mustChange : Bool)
    (hact : match act with | .chooseMode _ | .choosePermanents _ | .decline => True | _ => False)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (hok : g.applyAction caller act = .ok g')
    (hready : ∀ gMid,
      g' = { gMid.finishResolutionChoice with
        taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gMid.finishResolutionChoice.tasks) } →
      StackModesPreserved g gMid → AfterSbaPriorityReady gMid prio) :
    StackModesPreserved g g' := by
  rcases applyAction_retarget_ok_preserves_modes_step g g' caller q act targets slotIdx staged
      strictErrors mustChange hact hover hpending hlive hdec hok with hdir | ⟨gMid, hfin, hpresMid⟩
  · exact hdir
  · have htr := (finishResolutionChoice_afterSba_preserves_modes gMid prio (hready gMid hfin hpresMid)).1
    have hwrap : StackModesPreserved gMid.finishResolutionChoice g' := by
      rw [hfin]; exact StackModesPreserved.of_fields rfl rfl rfl
    exact (hpresMid.trans htr).trans hwrap

/-- CR 115.8: Through top-level `Game.applyAction`, sending `Action.chooseMode idx`
during retargeting fails with `"Illegal target (CR 601.2c)"` whenever
`idx ≥ g.players.size` (proving `Action.chooseMode` never switches modes). -/
theorem applyAction_chooseMode_retarget_ge_players_error (g : Game) (caller q : PlayerId)
    (idx : Nat) (targets : Array ObjectId) (c : ObjectId) (slotIdx : Nat)
    (staged : Array Target) (strictErrors mustChange : Bool)
    (hover : g.over = false)
    (hpending : g.pending = .resolutionChoice q (.retargetStackObjects targets slotIdx staged strictErrors mustChange))
    (hlive : g.stillInGame q = true)
    (hdec : g.decidesFor caller q = true)
    (h0 : targets[0]? = some c)
    (hge : g.players.size ≤ idx) :
    g.applyAction caller (.chooseMode idx) = .error "Illegal target (CR 601.2c)" := by
  rw [applyAction_retarget_reduce g caller q (.chooseMode idx) targets slotIdx staged strictErrors mustChange
    trivial hover hpending hlive hdec,
    applyActionFor_chooseMode_retarget_eq g q q idx targets slotIdx staged strictErrors mustChange hpending,
    answerResolutionChoice_retarget_reduce g q targets slotIdx staged strictErrors mustChange (.mode idx) hpending]
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  have hpsz : g1.players.size = g.players.size :=
    congrArg BatchStableFields.playersSize (change_pending_batchStableFields g0 .none)
  have herr := retargetStackObjectAtSlot_mode_ge_players_error g1 q targets c slotIdx staged
    strictErrors mustChange idx h0 (by omega)
  exact withFreshTaskScopeM_error_mr g "Illegal target (CR 601.2c)" _ herr

/-- CR 115.8: `defaultChoiceAction` for optional retargeting (`mustChange = false`)
always returns `.decline` (never switches modes). -/
theorem defaultChoiceAction_retarget_optional_eq_decline (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)
    (strictErrors forAgent : Bool) :
    g.defaultChoiceAction p (.retargetStackObjects targets slotIdx staged strictErrors false) forAgent =
      .decline := by
  unfold defaultChoiceAction
  rfl

/-! ## Section 5: Interpreter `chooseNewTargets` & Copy-with-New-Targets Preservation -/

/-- CR 115.8: `StackOp.chooseNewTargets objsExpr optional none` via
`execStackWithConts` and `execStack` unconditionally preserves every stack
entry's `chosenMode` and `extraModes` and every object's `abilityEffect` and
`triggeredAbility` (for single-target, multi-target, trigger-subject fallback,
and untargeted-mode no-op cases). -/
theorem execStackWithConts_chooseNewTargets_interactive_preserves_modes
    (g : Game) (ctx : InterpCtx) (objsExpr : ObjectExpr) (optional : Bool) :
    let res := g.execStackWithConts ctx (.chooseNewTargets objsExpr optional none)
    res.2.2 = #[] ∧ StackModesPreserved g res.1 := by
  unfold execStackWithConts execStackNoPause
  refine ⟨rfl, ?_⟩
  dsimp only
  split
  · exact StackModesPreserved.refl g
  · split
    · split
      · exact offerSpellRetarget_preserves_modes g ctx.controller _ 0 #[] (!optional)
      · exact StackModesPreserved.refl g
    · split
      · split
        · exact offerSpellRetarget_preserves_modes g ctx.controller _ 0 #[] (!optional)
        · exact beginResolutionChoice_preserves_modes g ctx.controller _ _
      · exact StackModesPreserved.refl g

theorem execStack_chooseNewTargets_interactive_preserves_modes
    (g : Game) (ctx : InterpCtx) (objsExpr : ObjectExpr) (optional : Bool) :
    StackModesPreserved g (g.execStack ctx (.chooseNewTargets objsExpr optional none)) := by
  have h := execStackWithConts_chooseNewTargets_interactive_preserves_modes g ctx objsExpr optional
  unfold execStack
  simp only [h.1, Array.isEmpty_empty, ↓reduceIte]
  exact h.2

/-- CR 115.8: When `objsExpr` resolves solely to stack objects whose chosen mode
has no targets (`e.targets = #[]`), `StackOp.chooseNewTargets objsExpr optional none`
is a complete no-op (it does not prompt or allow switching to a targeting mode). -/
theorem execStack_chooseNewTargets_untargeted_mode_noop
    (g : Game) (ctx : InterpCtx) (objsExpr : ObjectExpr) (optional : Bool)
    (hlive : g.stillInGame ctx.controller = true)
    (hnonEmpty : (resolveLiveObjects g (interpEnv g ctx) objsExpr).isEmpty = false)
    (hnoTgt : ((resolveLiveObjects g (interpEnv g ctx) objsExpr).filterMap fun o =>
      if o.zone == .stack && ((g.stackEntry? o.id).map (!·.targets.isEmpty)).getD false then
        some o.id
      else none).isEmpty = true) :
    g.execStack ctx (.chooseNewTargets objsExpr optional none) = g := by
  have hsz0 : ((resolveLiveObjects g (interpEnv g ctx) objsExpr).filterMap fun o =>
      if o.zone == .stack && ((g.stackEntry? o.id).map (!·.targets.isEmpty)).getD false then
        some o.id
      else none).size = 0 := by
    simpa [Array.isEmpty_iff] using hnoTgt
  have hnotPos : ¬ 0 < ((resolveLiveObjects g (interpEnv g ctx) objsExpr).filterMap fun o =>
      if o.zone == .stack && ((g.stackEntry? o.id).map (!·.targets.isEmpty)).getD false then
        some o.id
      else none).size := by omega
  unfold execStack execStackWithConts execStackNoPause
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnonEmpty, Bool.false_and,
    hnotPos, ↓reduceDIte, Array.isEmpty_empty]

private theorem foldl_preserves_modes {α : Type} (xs : Array α) (f : Game → α → Game)
    (hf : ∀ acc x, StackModesPreserved acc (f acc x)) (g : Game) :
    StackModesPreserved g (xs.foldl f g) := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing g with
  | nil => exact StackModesPreserved.refl g
  | cons x rest ih =>
    exact (hf g x).trans (ih (f g x))

/-- CR 115.8: `StackOp.chooseNewTargets objsExpr optional (some ftExpr)`
(fixed-permanent target redirect, e.g., Spellskite / Bolt Bend) unconditionally
preserves every stack entry's `chosenMode` and `extraModes` and every object's
`abilityEffect` and `triggeredAbility` (both optional `.chooseBool` and mandatory
redirect). -/
theorem execStackWithConts_chooseNewTargets_fixed_preserves_modes
    (g : Game) (ctx : InterpCtx) (objsExpr ftExpr : ObjectExpr) (optional : Bool) :
    StackModesPreserved g
      (g.execStackWithConts ctx (.chooseNewTargets objsExpr optional (some ftExpr))).1 := by
  unfold execStackWithConts
  dsimp only
  split
  · exact StackModesPreserved.refl g
  · cases hfx : (resolveLiveObjects g (interpEnv g ctx) ftExpr)[0]? with
    | none => exact StackModesPreserved.refl g
    | some fixedPerm =>
      dsimp only
      split
      · exact StackModesPreserved.refl g
      · split
        · exact StackModesPreserved.refl g
        · split
          · exact beginResolutionChoice_preserves_modes g ctx.controller _ _
          · refine foldl_preserves_modes _ (fun acc sp =>
              match acc.stackEntry? sp.id with
              | some se =>
                let newTgts := Array.replicate se.targets.size (.permanent fixedPerm.id)
                (acc.setStackEntryTargets sp.id newTgts se.dividedDamage).logMsg
                  s!"{acc.playerName ctx.controller} changes the target of {acc.name sp} to {acc.name fixedPerm}"
              | none => acc) (fun acc sp => ?_) g
            cases hse : acc.stackEntry? sp.id with
            | none => exact StackModesPreserved.refl acc
            | some se =>
              exact (setStackEntryTargets_preserves_modes acc sp.id _ se.dividedDamage).trans
                (logMsg_preserves_modes _ _)

/-- CR 115.8: For fixed-permanent redirect (`chooseNewTargets objsExpr optional (some ftExpr)`),
if `canRetargetSpellToPermanent` is `false` for every resolved stack spell/ability
under its already-chosen mode (even if `fixedPerm` would be legal for another mode),
`execStackWithConts` leaves the game completely unchanged. -/
theorem execStackWithConts_chooseNewTargets_fixed_ineligible_noop
    (g : Game) (ctx : InterpCtx) (objsExpr ftExpr : ObjectExpr) (optional : Bool)
    (fixedPerm : GameObject)
    (hlive : g.stillInGame ctx.controller = true)
    (hfixed : (resolveLiveObjects g (interpEnv g ctx) ftExpr)[0]? = some fixedPerm)
    (hbf : fixedPerm.isOnBattlefield = true)
    (hinelig : ∀ sp ∈ (resolveLiveObjects g (interpEnv g ctx) objsExpr).toList,
      sp.zone = .stack → ∀ se, g.stackEntry? sp.id = some se →
        se.targets.isEmpty = false →
        g.canRetargetSpellToPermanent se sp fixedPerm = false) :
    g.execStackWithConts ctx (.chooseNewTargets objsExpr optional (some ftExpr)) = (g, none, #[]) := by
  unfold execStackWithConts
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfixed, hbf]
  split
  · rfl
  · rename_i hne
    exfalso
    let elig := (resolveLiveObjects g (interpEnv g ctx) objsExpr).filter fun sp =>
      sp.zone == .stack &&
        match g.stackEntry? sp.id with
        | some se => !se.targets.isEmpty && g.canRetargetSpellToPermanent se sp fixedPerm
        | none => false
    have hne' : elig.isEmpty = false := by
      cases he : elig.isEmpty with
      | false => rfl
      | true => exact absurd he hne
    have hpos : 0 < elig.size := by
      by_cases h0 : elig.size = 0
      · have hemp : elig.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr h0
        rw [hemp] at hne'; cases hne'
      · omega
    have hmem : elig[0] ∈ elig.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hpos)
    rw [Array.toList_filter, List.mem_filter] at hmem
    rcases hmem with ⟨hsp, hcond⟩
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hz, hmatch⟩
    have hzeq : elig[0].zone = .stack := by
      cases hzo : elig[0].zone with
      | stack => rfl
      | _ => rw [hzo] at hz; cases hz
    cases hse : g.stackEntry? elig[0].id with
    | none => rw [hse] at hmatch; cases hmatch
    | some se =>
      rw [hse] at hmatch
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmatch
      have hbad := hinelig elig[0] hsp hzeq se hse hmatch.1
      rw [hbad] at hmatch
      cases hmatch.2

private theorem putObject_findObject?_of_fresh (g : Game) (o : GameObject)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hnotObj : g.findObjectIdx? o.id = none) :
    (g.putObject o).findObject? o.id = some o := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcntEq
  unfold putObject
  extract_lets g0
  have hg0 : g0 = g := by dsimp only [g0]; rw [hcntB]; rfl
  split
  · rename_i i hfind
    rw [hg0, hnotObj] at hfind
    cases hfind
  · let idx := g0.objects.size
    have hcnt0 : g0.stateIndex.objCount = g0.objects.size := by rw [hg0]; exact hcntEq
    let g1 : Game :=
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o idx hcnt0.symm }
    have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
      simp [g1, StateIndex.recordInsert, idx]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = some idx := by
      have ha := StateIndex.addZoneId_objFields (g0.stateIndex.setObjIdx o.id (some idx)) o.id o.zone
      change ({ (g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone with objCount := idx + 1 }).findObjIdx? o.id = some idx
      unfold StateIndex.findObjIdx?
      rw [ha.2.1, ha.2.2]
      exact StateIndex.setObjIdx_findObjIdx?_self g0.stateIndex o.id (some idx)
    have hidEq : (o.id == o.id) = true := Nat.beq_refl o.id.raw
    change g1.findObject? o.id = some o
    unfold findObject? Game.findObjectIdx?
    simp only [hg1Cnt, ↓reduceIte, hg1Find]
    simp [g1, idx, hidEq]

/-- CR 115.8 / 707.10: `applyStackObjectEvent (.copied orig copy controller)`
preserves the original stack object's `chosenMode`, `extraModes`, `targets`,
`abilityEffect`, and `triggeredAbility` verbatim on the newly created copy
(when `orig` is on the stack and `copy.id` is fresh). -/
theorem applyStackObjectEvent_copied_preserves_modal_fields (g : Game)
    (origId copyId : ObjectId) (copy : EventObject) (controller : PlayerId)
    (evIdx? : Option Nat) (orig : GameObject) (origE : StackEntry)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hcopyId : copy.id = some copyId)
    (hnotObj : g.findObjectIdx? copyId = none)
    (hnotStk : g.stack.findIdx? (·.objectId == copyId) = none)
    (horigObj : g.findObject? origId = some orig)
    (horigZone : orig.zone = .stack)
    (horigE : g.stackEntry? origId = some origE) :
    let g' := g.applyStackObjectEvent (.copied origId copy controller) evIdx?
    ∃ (hsz : g'.stack.size = g.stack.size + 1),
      (g'.stack[g.stack.size]'(by omega)).objectId = copyId ∧
      (g'.stack[g.stack.size]'(by omega)).targets = origE.targets ∧
      (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
      (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
      (∀ (i : Nat) (hi : i < g.stack.size),
        g'.stack[i]'(by omega) = g.stack[i]'hi) ∧
      (∃ copyObj, g'.findObject? copyId = some copyObj ∧
        copyObj.abilityEffect = orig.abilityEffect ∧
        copyObj.triggeredAbility = orig.triggeredAbility) := by
  have hzz : (Zone.stack == Zone.stack) = true := rfl
  have horigFilt : (g.findObject? origId).filter (·.zone == .stack) = some orig := by
    simp [horigObj, horigZone, hzz]
  have hseFind : g.stack.find? (·.objectId == origId) = some origE := horigE
  have hput_stk : ∀ (o : GameObject), (g.putObject o).stack = g.stack := by
    intro o
    unfold putObject
    dsimp only
    split <;> (dsimp only; split <;> rfl)
  have hstkCopy : (g.applyStackObjectEvent (.copied origId copy controller) evIdx?).stack =
      g.stack.push { origE with objectId := copyId, controller := controller } := by
    unfold applyStackObjectEvent
    dsimp only
    simp only [hcopyId, Option.getD_some, horigFilt, hseFind]
    split
    · rename_i i hfind
      rw [hput_stk, hcopyId, Option.getD_some, hnotStk] at hfind
      cases hfind
    · rw [hput_stk]
  refine ⟨by rw [hstkCopy]; simp,
    by simp only [hstkCopy]; simp,
    by simp only [hstkCopy]; simp,
    by simp only [hstkCopy]; simp,
    by simp only [hstkCopy]; simp,
    fun i hi => by simp only [hstkCopy]; simp [Array.getElem_push_lt hi], ?_⟩
  unfold applyStackObjectEvent
  dsimp only
  simp only [hcopyId, Option.getD_some, horigFilt, hseFind]
  refine ⟨_, putObject_findObject?_of_fresh g _ hcntEq hnotObj, rfl, rfl⟩

private theorem nextEffectId_batchStableFields (g : Game) (n : Nat) :
    batchStableFields { g with nextEffectId := n } = batchStableFields g := rfl

private theorem record_stackObjectCopied_preserves_modal_fields (g : Game)
    (src : GameObject) (copyId : ObjectId) (copySnap : EventObject)
    (controller : PlayerId) (resolvedCause : EventCause) (origE : StackEntry)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hcopyId : copySnap.id = some copyId)
    (hzone : src.zone = .stack)
    (horigObj : g.findObject? src.id = some src)
    (horigE : g.stackEntry? src.id = some origE)
    (hfreshObj : g.findObjectIdx? copyId = none)
    (hfreshStk : g.stack.findIdx? (·.objectId == copyId) = none) :
    let gRec := g.record (GameEvent.stackObjectCopied g.turnNumber src.id copySnap controller (cause := resolvedCause))
    ∃ (gApp : Game) (_hbf : batchStableFields gRec = batchStableFields gApp) (hsz : gApp.stack.size = g.stack.size + 1),
      (gApp.stack[g.stack.size]'(by omega)).objectId = copyId ∧
      (gApp.stack[g.stack.size]'(by omega)).targets = origE.targets ∧
      (gApp.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
      (gApp.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
      (∀ (i : Nat) (hi : i < g.stack.size), gApp.stack[i]'(by omega) = g.stack[i]'hi) ∧
      (∃ copyObj, gApp.findObject? copyId = some copyObj ∧
        copyObj.abilityEffect = src.abilityEffect ∧
        copyObj.triggeredAbility = src.triggeredAbility) := by
  unfold record applyEvent GameEvent.stackObjectCopied
  have hsingle : ∀ (g0 : Game) (bid : BatchId),
      g0.stack = g.stack → g0.objects = g.objects → objIndexView g0.stateIndex = objIndexView g.stateIndex →
      let g1 := (g0.applySingleRulesEventInBatch bid
        (GameEvent.rules g.turnNumber (.stackObject (.copied src.id copySnap controller)) resolvedCause)).1
      ∃ (gApp : Game) (_hbf : batchStableFields g1 = batchStableFields gApp) (hsz : gApp.stack.size = g.stack.size + 1),
        (gApp.stack[g.stack.size]'(by omega)).objectId = copyId ∧
        (gApp.stack[g.stack.size]'(by omega)).targets = origE.targets ∧
        (gApp.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
        (gApp.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
        (∀ (i : Nat) (hi : i < g.stack.size), gApp.stack[i]'(by omega) = g.stack[i]'hi) ∧
        (∃ copyObj, gApp.findObject? copyId = some copyObj ∧
          copyObj.abilityEffect = src.abilityEffect ∧
          copyObj.triggeredAbility = src.triggeredAbility) := by
    intro g0 bid hstk hobj hix
    unfold applySingleRulesEventInBatch
    dsimp only
    generalize g0.resolveCauseInBatch
      ((g0.currentBatch.map (fun (x : BatchId × Option EventCause) => x.2)).join) resolvedCause = rc
    rcases rc with ⟨cause', bumpId?, nextBatchCause?⟩
    simp only [hcopyId, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    let gPre : Game :=
      { g0.pushEvent (GameEvent.rules g.turnNumber (.stackObject (.copied src.id copySnap controller)) cause' (some bid)) with
        nextBatchId := max g0.nextBatchId (bid.raw + 1)
        currentBatch := g0.currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
    have hpreIx : objIndexView gPre.stateIndex = objIndexView g.stateIndex :=
      (pushEvent_objIndexView g0 _).trans hix
    have hpreStk : gPre.stack = g.stack := hstk
    have hpreObj : gPre.objects = g.objects := hobj
    have hpreCnt : gPre.stateIndex.objCount = gPre.objects.size :=
      (congrArg ObjIndexView.objCount hpreIx).trans (hcntEq.trans (congrArg Array.size hpreObj).symm)
    have hpreFindEq : ∀ id, gPre.findObjectIdx? id = g.findObjectIdx? id := fun id =>
      Game.findObjectIdx?_eq_of_sameObjIds (by rw [hpreObj])
        (fun k hk => by simp [hpreObj])
        (congrArg ObjIndexView.objCount hpreIx)
        (congrArg ObjIndexView.objSlots hpreIx)
        (congrArg ObjIndexView.objOverflow hpreIx) id
    have hpreNotObj : gPre.findObjectIdx? copyId = none :=
      (hpreFindEq copyId).trans hfreshObj
    have hpreNotStk : gPre.stack.findIdx? (·.objectId == copyId) = none := by
      rw [hpreStk]; exact hfreshStk
    have hpreOrigObj : gPre.findObject? src.id = some src := by
      unfold findObject?
      rw [hpreFindEq src.id, hpreObj]
      exact horigObj
    have hpreOrigE : gPre.stackEntry? src.id = some origE := by
      unfold stackEntry?; rw [hpreStk]; exact horigE
    rcases applyStackObjectEvent_copied_preserves_modal_fields gPre src.id copyId
      copySnap controller (some g0.events.size) src origE hpreCnt hcopyId hpreNotObj hpreNotStk
      hpreOrigObj hzone hpreOrigE with ⟨hsz, hoid, htgt, hcm, hem, hprev, hco⟩
    simp only [hpreStk] at hsz hoid htgt hcm hem hprev
    have hbf : batchStableFields (gPre.applyChange (.rules (.stackObject (.copied src.id copySnap controller))) (some g0.events.size)) =
        batchStableFields (gPre.applyStackObjectEvent (.copied src.id copySnap controller) (some g0.events.size)) := by
      rw [applyChange_batchStableFields]; rfl
    refine ⟨gPre.applyStackObjectEvent (.copied src.id copySnap controller) (some g0.events.size), ?_, hsz, hoid, htgt, hcm, hem, hprev, hco⟩
    cases bumpId? with
    | none => exact hbf
    | some actualId =>
      exact (nextEffectId_batchStableFields _ _).trans hbf
  cases hcb : g.currentBatch with
  | some p => exact hsingle g p.1 rfl rfl rfl
  | none =>
    dsimp only
    rcases hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩ rfl rfl rfl with
      ⟨gApp, hbf1, hsz, hoid, htgt, hcm, hem, hprev, hco⟩
    refine ⟨gApp, ?_, hsz, hoid, htgt, hcm, hem, hprev, hco⟩
    split
    · rw [closeBatch_batchStableFields]; exact hbf1
    · rw [flushPendingPfeCheck_batchStableFields, closeBatch_batchStableFields]; exact hbf1

/-- CR 115.8 / 707.10: `copyStackSpellWithId` on a live stack modal spell or
ability produces a copy carrying the exact same `targets`, `chosenMode`,
`extraModes`, `abilityEffect`, and `triggeredAbility` (while preserving every
existing stack entry verbatim). -/
theorem copyStackSpellWithId_preserves_modal_fields (g : Game) (src : GameObject)
    (controller : PlayerId) (cause : Option EventCause := none)
    (nonlegendary : Bool := false) (enterMods? : Option EnterMods := none)
    (origE : StackEntry)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame controller = true)
    (hzone : src.zone = .stack)
    (hcop : g.spellCantBeCopied src = false)
    (hnoMods : enterMods? = none)
    (horigObj : g.findObject? src.id = some src)
    (horigE : g.stackEntry? src.id = some origE)
    (hfreshObj : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hfreshStk : g.stack.findIdx? (·.objectId == ⟨g.nextObjectId⟩) = none) :
    let (g', cid?) := g.copyStackSpellWithId src controller cause nonlegendary enterMods?
    cid? = some ⟨g.nextObjectId⟩ ∧
    ∃ (hsz : g'.stack.size = g.stack.size + 1),
      (g'.stack[g.stack.size]'(by omega)).objectId = ⟨g.nextObjectId⟩ ∧
      (g'.stack[g.stack.size]'(by omega)).targets = origE.targets ∧
      (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
      (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
      (∀ (i : Nat) (hi : i < g.stack.size),
        g'.stack[i]'(by omega) = g.stack[i]'hi) ∧
      (∃ copyObj, g'.findObject? ⟨g.nextObjectId⟩ = some copyObj ∧
        copyObj.abilityEffect = src.abilityEffect ∧
        copyObj.triggeredAbility = src.triggeredAbility) := by
  unfold copyStackSpellWithId
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcop, hnoMods]
  refine ⟨trivial, ?_⟩
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  let copySnap : EventObject :=
    if src.status.faceDown then
      let masked := g.copiableValues src
      let effMasked :=
        if nonlegendary then
          { masked with
            supertypes := masked.supertypes.filter (· != Supertype.legendary)
            otherFace := masked.otherFace.map fun (f : CardDef) =>
              { f with supertypes := f.supertypes.filter (· != Supertype.legendary) } }
        else masked
      { g.snapshot src with
        id := some copyId
        name := ""
        owner := controller
        controller := some controller
        zone := .stack
        supertypes := if nonlegendary then (g.snapshot src).supertypes.filter (· != Supertype.legendary) else (g.snapshot src).supertypes
        isCopy := true
        isCommander := false
        printed := some effMasked
        copiable := some effMasked
        adventurerCard := none
        faceDown := true }
    else
      let effCard? : Option CardDef :=
        if nonlegendary then
          some { g.copiableValues src with
            supertypes := (g.copiableValues src).supertypes.filter (· != Supertype.legendary)
            otherFace := (g.copiableValues src).otherFace.map fun (f : CardDef) =>
              { f with supertypes := f.supertypes.filter (· != Supertype.legendary) } }
        else none
      { g.snapshot src with
        id := some copyId
        owner := controller
        controller := some controller
        zone := .stack
        supertypes := if nonlegendary then (g.snapshot src).supertypes.filter (· != Supertype.legendary) else (g.snapshot src).supertypes
        printed := effCard?.orElse (fun _ => (g.snapshot src).printed)
        copiable := effCard?.orElse (fun _ => (g.snapshot src).copiable)
        isCopy := true
        isCommander := false }
  let resolvedCause : EventCause :=
    match cause with
    | some c => c
    | none => g.resolveOptionalCause (g.resolvingOneShotCause controller (some src.id)) (some src.id) (some controller)
  let logStr : String :=
    s!"A copy of {if src.status.faceDown then "face-down spell" else g.name src} is created"
  let gOut : Game :=
    (g.record (GameEvent.stackObjectCopied g.turnNumber src.id copySnap controller (cause := resolvedCause))).logMsg logStr
  have hcopyId : copySnap.id = some copyId := by
    dsimp only [copySnap]; split <;> rfl
  rcases record_stackObjectCopied_preserves_modal_fields g src copyId copySnap controller resolvedCause origE
    hcntEq hcopyId hzone horigObj horigE hfreshObj hfreshStk with
    ⟨gApp, hbf, hsz, hoid, htgt, hcm, hem, hprev, ⟨co, hco, hae, hta⟩⟩
  have hlogBf : batchStableFields gOut = batchStableFields gApp :=
    (logMsg_batchStableFields _ logStr).trans hbf
  have hstkEq : gOut.stack = gApp.stack := congrArg BatchStableFields.stack hlogBf
  have hpres : StackModesPreserved gApp gOut := StackModesPreserved.of_batchStableFields hlogBf.symm
  change ∃ (hsz' : gOut.stack.size = g.stack.size + 1),
    (gOut.stack[g.stack.size]'(by omega)).objectId = copyId ∧
    (gOut.stack[g.stack.size]'(by omega)).targets = origE.targets ∧
    (gOut.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
    (gOut.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
    (∀ (i : Nat) (hi : i < g.stack.size), gOut.stack[i]'(by omega) = g.stack[i]'hi) ∧
    (∃ copyObj, gOut.findObject? copyId = some copyObj ∧
      copyObj.abilityEffect = src.abilityEffect ∧
      copyObj.triggeredAbility = src.triggeredAbility)
  refine ⟨by rw [hstkEq]; exact hsz,
    by simp only [hstkEq]; exact hoid,
    by simp only [hstkEq]; exact htgt,
    by simp only [hstkEq]; exact hcm,
    by simp only [hstkEq]; exact hem,
    fun i hi => by simp only [hstkEq]; exact hprev i hi, ?_⟩
  have hae' := hpres.findObject?_abilityEffect copyId
  have hta' := hpres.findObject?_triggeredAbility copyId
  rw [hco] at hae' hta'
  cases hfo : gOut.findObject? copyId with
  | none => rw [hfo] at hae'; simp at hae'
  | some co' =>
    rw [hfo] at hae' hta'
    simp only [Option.map_some, Option.some.injEq] at hae' hta'
    exact ⟨co', rfl, hae'.symm.trans hae, hta'.symm.trans hta⟩

private theorem beginResolutionChoice_pending_eq (g : Game) (p : PlayerId)
    (choice : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p choice msg).pending = .resolutionChoice p choice := by
  unfold beginResolutionChoice
  extract_lets g1 g2
  have h2 : g2.pending = .resolutionChoice p choice :=
    congrArg BatchStableFields.pending (change_pending_batchStableFields g1 (.resolutionChoice p choice))
  split
  · exact h2
  · exact (congrArg BatchStableFields.pending (logMsg_batchStableFields g2 msg)).trans h2

private theorem beginResolutionChoice_stack_eq (g : Game) (p : PlayerId)
    (choice : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p choice msg).stack = g.stack := by
  unfold beginResolutionChoice
  extract_lets g1 g2
  have h1 : g1.stack = g.stack := by
    dsimp only [g1]
    split
    · exact congrArg BatchStableFields.stack (change_pushContinuationFrame_batchStableFields g {})
    · rfl
  have h2 : g2.stack = g.stack :=
    (congrArg BatchStableFields.stack (change_pending_batchStableFields g1 (.resolutionChoice p choice))).trans h1
  split
  · exact h2
  · exact (congrArg BatchStableFields.stack (logMsg_batchStableFields g2 msg)).trans h2

/-- CR 115.8 / 707.10: `copySingleStackOrCard` with `copiesN = 1` and
`mayNewTargets = true` on a targeted modal spell/ability creates a copy with
the exact same `chosenMode`, `extraModes`, `abilityEffect`, and
`triggeredAbility` and opens `.retargetStackObjects #[copyId] 0 #[] true false`. -/
theorem copySingleStackOrCard_one_mayNewTargets_preserves_modal_fields
    (g : Game) (copier : PlayerId) (spell : GameObject) (cause : EventCause)
    (origE : StackEntry)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame copier = true)
    (hzone : spell.zone = .stack)
    (hcop : g.spellCantBeCopied spell = false)
    (horigObj : g.findObject? spell.id = some spell)
    (horigE : g.stackEntry? spell.id = some origE)
    (htgt : origE.targets.isEmpty = false)
    (hfreshObj : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hfreshStk : g.stack.findIdx? (·.objectId == ⟨g.nextObjectId⟩) = none) :
    let copyId : ObjectId := ⟨g.nextObjectId⟩
    let g' := g.copySingleStackOrCard copier spell 1 true cause
    g'.pending = .resolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false) ∧
    ∃ (hsz : g'.stack.size = g.stack.size + 1),
      (g'.stack[g.stack.size]'(by omega)).objectId = copyId ∧
      (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
      (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
      (∃ copyObj, g'.findObject? copyId = some copyObj ∧
        copyObj.abilityEffect = spell.abilityEffect ∧
        copyObj.triggeredAbility = spell.triggeredAbility) := by
  have hcp := copyStackSpellWithId_preserves_modal_fields g spell copier (some cause) false none
    origE hcntEq hlive hzone hcop rfl horigObj horigE hfreshObj hfreshStk
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  cases hg1 : g.copyStackSpellWithId spell copier (some cause) false none with
  | mk g1 cid? =>
    simp only [hg1] at hcp
    rcases hcp with ⟨hcid, hsz, hoid, hcopyTgt, hcm, hem, hprev, ⟨co, hco, hae, hta⟩⟩
    subst hcid
    have hseCopy : g1.stackEntry? copyId = some (g1.stack[g.stack.size]'(by omega)) := by
      unfold stackEntry?
      rw [← Array.find?_toList]
      have hsplit : g1.stack.toList = (g1.stack.extract 0 g.stack.size).toList ++ [g1.stack[g.stack.size]'(by omega)] := by
        apply List.ext_getElem
        · simp [hsz]
        · intro i hi1 hi2
          by_cases hlt : i < g.stack.size
          · have hlt' : i < (g1.stack.extract 0 g.stack.size).toList.length := by simp [hsz, hlt]
            rw [List.getElem_append_left hlt']
            simp
          · have hiEq : i = g.stack.size := by simp [hsz] at hi1; omega
            subst hiEq
            have hle' : (g1.stack.extract 0 g.stack.size).toList.length ≤ g.stack.size := by simp [hsz]
            rw [List.getElem_append_right hle']
            simp [hsz]
      rw [hsplit, List.find?_append]
      have hleftNone : ((g1.stack.extract 0 g.stack.size).toList.find? (fun e => e.objectId == copyId)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx
        have hidxLt : idx < g.stack.size := by simpa [hsz] using hidx
        have hxEq : x = g1.stack[idx]'(by omega) := by
          simpa [Array.getElem_extract] using hget.symm
        rw [hxEq, hprev idx hidxLt]
        have hnone := Array.findIdx?_eq_none_iff.mp hfreshStk (g.stack[idx]'hidxLt) (Array.getElem_mem hidxLt)
        simp [copyId, hnone]
      rw [hleftNone]
      have hbeq : (copyId == copyId) = true := Nat.beq_refl g.nextObjectId
      simp [hoid, copyId, hbeq]
    have hfilt : ((g1.stackEntry? copyId).map (!·.targets.isEmpty)).getD false = true := by
      simp [hseCopy, hcopyTgt, htgt]
    have hfiltArr : (#[copyId].filter fun cid =>
        ((g1.stackEntry? cid).map (!·.targets.isEmpty)).getD false) = #[copyId] := by
      rw [← Array.toList_inj, Array.toList_filter]
      simp [hfilt]
    have hzz : (Zone.stack == Zone.stack) = true := rfl
    have hrange : List.range 1 = [0] := rfl
    have hpushEmpty : (#[] : Array ObjectId).push copyId = #[copyId] := rfl
    have hneEmpty : (#[copyId] : Array ObjectId).isEmpty = false := rfl
    have h1ne0 : (1 == 0) = false := rfl
    have hg'Eq : g.copySingleStackOrCard copier spell 1 true cause =
        g1.beginResolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false)
          s!"{g1.playerName copier} may choose new targets for the copies" := by
      unfold copySingleStackOrCard copySingleStackOrCardCollecting
      dsimp only [copyId] at hpushEmpty hfiltArr hneEmpty ⊢
      simp only [h1ne0, hlive, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        hzone, hzz, hrange, List.foldl_cons, List.foldl_nil, hg1, hpushEmpty,
        Array.isEmpty_empty, hfiltArr, hneEmpty]
    suffices hgoal : ∀ g' : Game,
        g' = g1.beginResolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false)
          s!"{g1.playerName copier} may choose new targets for the copies" →
        g'.pending = .resolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false) ∧
        ∃ (hsz' : g'.stack.size = g.stack.size + 1),
          (g'.stack[g.stack.size]'(by omega)).objectId = copyId ∧
          (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
          (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
          (∃ copyObj, g'.findObject? copyId = some copyObj ∧
            copyObj.abilityEffect = spell.abilityEffect ∧
            copyObj.triggeredAbility = spell.triggeredAbility) by
      exact hgoal _ hg'Eq
    intro g' hg'Eq'
    subst hg'Eq'
    have hpres := beginResolutionChoice_preserves_modes g1 copier
      (.retargetStackObjects #[copyId] 0 #[] true false)
      s!"{g1.playerName copier} may choose new targets for the copies"
    have hbstk := beginResolutionChoice_stack_eq g1 copier
      (.retargetStackObjects #[copyId] 0 #[] true false)
      s!"{g1.playerName copier} may choose new targets for the copies"
    refine ⟨beginResolutionChoice_pending_eq _ _ _ _, by rw [hbstk]; exact hsz,
      by simp only [hbstk]; exact hoid,
      by simp only [hbstk]; exact hcm,
      by simp only [hbstk]; exact hem, ?_⟩
    have hae' := hpres.findObject?_abilityEffect copyId
    have hta' := hpres.findObject?_triggeredAbility copyId
    rw [hco] at hae' hta'
    cases hfo : (g1.beginResolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false)
        s!"{g1.playerName copier} may choose new targets for the copies").findObject? copyId with
    | none => rw [hfo] at hae'; simp at hae'
    | some co' =>
      rw [hfo] at hae' hta'
      simp only [Option.map_some, Option.some.injEq] at hae' hta'
      exact ⟨co', rfl, hae'.symm.trans hae, hta'.symm.trans hta⟩

/-- CR 115.8 / 707.10: Executing `StackOp.copyStackObject` (`copies := .const 1`,
`mayNewTargets := true`, `chooseOne := true`) through `Game.execStack` on a
single live targeted modal spell/ability preserves its `chosenMode`, `extraModes`,
`abilityEffect`, and `triggeredAbility` onto the copy and opens
`.retargetStackObjects #[copyId] 0 #[] true false`. -/
theorem execStack_copyStackObject_one_mayNewTargets_preserves_modal_fields
    (g : Game) (ctx : InterpCtx) (objsExpr : ObjectExpr) (spell : GameObject)
    (origE : StackEntry)
    (hcntEq : g.stateIndex.objCount = g.objects.size)
    (hlive : g.stillInGame ctx.controller = true)
    (hobjs : resolveLiveObjects g (interpEnv g ctx) objsExpr = #[spell])
    (hzone : spell.zone = .stack)
    (hcop : g.spellCantBeCopied spell = false)
    (horigObj : g.findObject? spell.id = some spell)
    (horigE : g.stackEntry? spell.id = some origE)
    (htgt : origE.targets.isEmpty = false)
    (hfreshObj : g.findObjectIdx? ⟨g.nextObjectId⟩ = none)
    (hfreshStk : g.stack.findIdx? (·.objectId == ⟨g.nextObjectId⟩) = none) :
    let copyId : ObjectId := ⟨g.nextObjectId⟩
    let g' := g.execStack ctx (.copyStackObject objsExpr (.const 1) true none true)
    g'.pending = .resolutionChoice ctx.controller (.retargetStackObjects #[copyId] 0 #[] true false) ∧
    ∃ (hsz : g'.stack.size = g.stack.size + 1),
      (g'.stack[g.stack.size]'(by omega)).objectId = copyId ∧
      (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
      (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
      (∃ copyObj, g'.findObject? copyId = some copyObj ∧
        copyObj.abilityEffect = spell.abilityEffect ∧
        copyObj.triggeredAbility = spell.triggeredAbility) := by
  have heval : (EvalExpr.evalValue g (interpEnv g ctx) (.const 1)).toNat = 1 := rfl
  have hres : resolveLivingPlayerOpt g (interpEnv g ctx) none ctx.controller = some ctx.controller := by
    unfold resolveLivingPlayerOpt
    simp [hlive]
  unfold execStack execStackWithConts
  simp only [heval, hres, hobjs, Array.size_singleton, Nat.lt_succ_self, ↓reduceDIte,
    Nat.lt_irrefl, ↓reduceIte, Array.getElem_singleton]
  exact copySingleStackOrCard_one_mayNewTargets_preserves_modal_fields g ctx.controller spell
    (interpCause g ctx) origE hcntEq hlive hzone hcop
    horigObj horigE htgt hfreshObj hfreshStk

/-! ## Section 6: Concrete End-to-End Non-Vacuity Witnesses (CR 115.8) -/

private theorem array_contains_exists_beq {α : Type} [BEq α] {xs : Array α} {a : α}
    (h : xs.contains a = true) : ∃ x ∈ xs.toList, (a == x) = true := by
  unfold Array.contains at h
  rw [← Array.any_toList, List.any_eq_true] at h
  exact h

private theorem mem_foldl_pushUniqueTarget {xs init : Array Target} {t : Target}
    (h : t ∈ (xs.foldl pushUniqueTarget init).toList) :
    t ∈ init.toList ∨ t ∈ xs.toList := by
  rw [← Array.foldl_toList] at h
  have hlist : ∀ (ys : List Target) (acc : Array Target),
      t ∈ (ys.foldl pushUniqueTarget acc).toList → t ∈ acc.toList ∨ t ∈ ys := by
    intro ys
    induction ys with
    | nil => intro acc hacc; exact Or.inl hacc
    | cons y rest ih =>
      intro acc hacc
      rw [List.foldl_cons] at hacc
      rcases ih (pushUniqueTarget acc y) hacc with h1 | h2
      · unfold pushUniqueTarget at h1
        split at h1
        · exact Or.inl h1
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1' | rfl
          · exact Or.inl h1'
          · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  exact hlist xs.toList init h

/-- A `Target.player` is never a legal target for a `TargetSpec.creature` slot
(CR 115.1 / 115.8: player targets from another mode can never satisfy a
permanent-targeting chosen mode). -/
theorem not_mem_legalTargetsForSlot_creature_player (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (priorSlots : Array (Array Target))
    (q : PlayerId) :
    (g.legalTargetsForSlot caster (TargetSpec.creature.slotAtPos 0) sourceId stackSelfId priorSlots).contains
      (.player q) = false := by
  cases hc : (g.legalTargetsForSlot caster (TargetSpec.creature.slotAtPos 0) sourceId stackSelfId priorSlots).contains (.player q) with
  | false => rfl
  | true =>
    exfalso
    have hmem : Target.player q ∈
        (g.legalTargetsForSlot caster (TargetSpec.creature.slotAtPos 0) sourceId stackSelfId priorSlots).toList := by
      rcases array_contains_exists_beq hc with ⟨x, hx, hbeq⟩
      have hxEq : x = .player q := by
        cases x with
        | player pid =>
          cases pid with | mk a =>
            cases q with | mk b =>
              change (b == a) = true at hbeq
              have : b = a := beq_iff_eq.mp hbeq
              subst this; rfl
        | permanent _ | card _ => cases hbeq
      subst hxEq
      exact hx
    have hslot : TargetSpec.creature.slotAtPos 0 =
        { domain := .object .battlefield (.hasType .creature), count := .exact 1 } := by
      unfold TargetSpec.slotAtPos TargetSpec.slotAtPos? TargetSpec.slotAtPos?.go
      simp [TargetSpec.creature, TargetSpec.ofDomain, TargetSpec.single, TargetSlot.width,
        CountRange.maxCount, CountRange.maxCount?, TargetDomain.creature]
    rw [hslot] at hmem
    unfold legalTargetsForSlot effectiveSlotDomain at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    unfold legalTargetsForDomain legalTargetsForDomainLeaf at hmem
    dsimp only [ZoneSetSpec.battlefield] at hmem
    rw [← Array.foldl_toList] at hmem
    dsimp only at hmem
    rcases mem_foldl_pushUniqueTarget hmem with hnil | hperm
    · simp at hnil
    · unfold legalPermanentTargets at hperm
      rw [Array.toList_map, List.mem_map] at hperm
      rcases hperm with ⟨_, _, heq⟩
      cases heq

/-- A `Target.permanent` is never a legal target for a `TargetSpec.player` slot
(CR 115.1 / 115.8: permanent targets from another mode can never satisfy a
player-targeting chosen mode). -/
theorem not_mem_legalTargetsForSlot_player_permanent (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (priorSlots : Array (Array Target))
    (oid : ObjectId) :
    (g.legalTargetsForSlot caster (TargetSpec.player.slotAtPos 0) sourceId stackSelfId priorSlots).contains
      (.permanent oid) = false := by
  cases hc : (g.legalTargetsForSlot caster (TargetSpec.player.slotAtPos 0) sourceId stackSelfId priorSlots).contains (.permanent oid) with
  | false => rfl
  | true =>
    exfalso
    have hmem : Target.permanent oid ∈
        (g.legalTargetsForSlot caster (TargetSpec.player.slotAtPos 0) sourceId stackSelfId priorSlots).toList := by
      rcases array_contains_exists_beq hc with ⟨x, hx, hbeq⟩
      have hxEq : x = .permanent oid := by
        cases x with
        | permanent id =>
          cases id with | mk a =>
            cases oid with | mk b =>
              change (b == a) = true at hbeq
              have : b = a := beq_iff_eq.mp hbeq
              subst this; rfl
        | player _ | card _ => cases hbeq
      subst hxEq
      exact hx
    have hslot : TargetSpec.player.slotAtPos 0 =
        { domain := .player .any, count := .exact 1 } := by
      unfold TargetSpec.slotAtPos TargetSpec.slotAtPos? TargetSpec.slotAtPos?.go
      simp [TargetSpec.player, TargetSpec.ofDomain, TargetSpec.single, TargetSlot.width,
        CountRange.maxCount, CountRange.maxCount?, TargetDomain.anyPlayer]
    rw [hslot] at hmem
    unfold legalTargetsForSlot effectiveSlotDomain at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    unfold legalTargetsForDomain legalTargetsForDomainLeaf legalPlayerTargets playerTargets at hmem
    dsimp only at hmem
    rw [Array.toList_map, List.mem_map] at hmem
    rcases hmem with ⟨_, _, heq⟩
    cases heq

private theorem baseCard_clean_stack (g : Game) (o : GameObject)
    (hzone : o.zone = .stack)
    (hfd : o.status.faceDown = false)
    (heff : g.activeEffects = #[]) :
    g.baseCard o = o.printed := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hzb : (Zone.stack == Zone.battlefield) = false := rfl
  unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
  simp [hzone, hfd, hls, hzb]

private theorem evalLayer3_clean (g : Game) (o : GameObject)
    (heff : g.activeEffects = #[]) :
    g.evalLayer3 o = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  unfold evalLayer3
  simp [hls]

private theorem staticAbilities_clean_stack_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hzone : o.zone = .stack)
    (hcnts : o.status.counters = #[])
    (hfd : o.status.faceDown = false)
    (hst : o.printed.staticAbilities = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.staticAbilities o = #[] := by
  have hzb : (Zone.stack == Zone.battlefield) = false := rfl
  have hnonBf : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield; simp [hzone, hzb]
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hbc : g.baseCard o = o.printed := baseCard_clean_stack g o hzone hfd heff
  have hmask : isFaceDownMasked o = false := by
    unfold isFaceDownMasked; simp [hfd]
  have hsc :
      (scanLayer6Board g {} #[] #[] .statics o (isStackAbilityObj o)).hasBoardStaticGrant = false ∧
      (scanLayer6Board g {} #[] #[] .statics o (isStackAbilityObj o)).hasBoardStripOrGrant = false ∧
      (scanLayer6Board g {} #[] #[] .statics o (isStackAbilityObj o)).hasBoardAnyL6 = false ∧
      (scanLayer6Board g {} #[] #[] .statics o (isStackAbilityObj o)).hasBoardKwL6 = false ∧
      (scanLayer6Board g {} #[] #[] .statics o (isStackAbilityObj o)).hasBoardKwDepL6 = false := by
    unfold scanLayer6Board
    cases isStackAbilityObj o <;> simp [hnonBf]
  have hself : evalLayer6SelfPending g o false false false (isStackAbilityObj o) false #[] = #[] := by
    unfold evalLayer6SelfPending; simp [hnonBf, hcnts]
  have hprep :
      (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).pending = #[] ∧
      (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).isMaskedOrStripped = false ∧
      (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).mappedOwnStatics = #[] ∧
      (evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).oTcs = #[] := by
    unfold evalLayer6Prepare evalLayer6PrepareCore
    dsimp only
    have hne : (Layer6Mode.statics != Layer6Mode.statics) = false := rfl
    have heqF : (Layer6Mode.statics == Layer6Mode.full) = false := rfl
    have hskw : (Layer6Mode.statics == Layer6Mode.keywords) = false := rfl
    have htcs : g.evalLayer3 o = #[] := evalLayer3_clean g o heff
    simp only [hbf, hcmd, hnonBf, hls, hsc.1, hsc.2.1, hsc.2.2.2.2,
      hmask, hst, hne, heqF, hskw, htcs,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Array.foldl_empty, hself]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hfin : ∀ (trackKw : Bool) (oTcs : Array TextChange) (ilm : Array ActivatedAbility)
      (ps : Option (GameObject → Array StaticAbility)) (st : Layer6State),
      (finalizeLayer6State g .statics trackKw o o.printed oTcs ilm ps st).staticsWithTs = st.staticsWithTs := by
    intro trackKw oTcs ilm ps st
    unfold finalizeLayer6State
    simp only [hnonBf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  unfold staticAbilities evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
  unfold runLayer6Entries
  rw [hprep.1]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rw [hfin, hprep.2.1, hprep.2.2.1, hprep.2.2.2]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold mkLayer6InitState
  dsimp only
  simp only [Array.isEmpty_empty, Bool.or_true, ↓reduceIte]
  cases (Layer6Mode.statics == Layer6Mode.statics &&
      !(g.evalLayer6Prepare Layer6Mode.statics (some fun need m x => g.evalLayer6Aux need m 1 x) o
        o.printed).trackKw) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.map_empty]

private theorem staticTargetSpec_ofDomain (d : TargetDomain) :
    StaticTargetSpec (TargetSpec.ofDomain d) := by
  intro sl hsl
  have hmem : sl = { domain := d, count := .exact 1 } := by
    simpa [TargetSpec.ofDomain, TargetSpec.single] using hsl
  subst hmem
  exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

private theorem staticTargetSpec_none : StaticTargetSpec TargetSpec.none := by
  intro sl hsl
  simp [TargetSpec.none] at hsl

private theorem chosenXOf?_none_of_no_cast_events (g : Game) (id : ObjectId)
    (hobj : (g.findObject? id).bind (·.chosenX) = none)
    (hev : GameEvent.chosenXOf? g.events id = none) :
    g.chosenXOf? id = none := by
  unfold Game.chosenXOf?
  rw [hobj, hev]
  rfl

private theorem change_pending_events_eq (g : Game) (p : Pending) :
    (g.change (.pending p)).events = g.events.push (.engine g.turnNumber (.pending p)) := by
  unfold change applyEngineEvent; dsimp only [GameEvent.change]
  unfold applyChange
  dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
    updatePhasedOutTracking, pushEvent]
  rfl

private def mrModeDestroyCreature : Effect :=
  { targets := TargetSpec.creature
    body := .moveZone (.target 0) .graveyard .destroy }

private def mrModeGainLifePlayer : Effect :=
  { targets := TargetSpec.player
    body := .life (.gain (.target 0) (.const 3)) }

private def mrModeDrawCard : Effect :=
  { targets := TargetSpec.none
    body := .player (.drawCards .you (.const 1)) }

private def mrThreeModeSpec : ModalSpec :=
  { modes := #[mrModeDestroyCreature, mrModeGainLifePlayer, mrModeDrawCard] }

private def mrThreeModeSpellCard : CardDef :=
  { name := "Modal Charm"
    types := #[.instant]
    spellAbility := some { effect := { body := .chooseModes mrThreeModeSpec } } }

private def mrModalActivatedAbility : ActivatedAbility :=
  { cost := CostSpec.tapOnly
    effect := { body := .chooseModes mrThreeModeSpec } }

private def mrModalActivatedCard : CardDef :=
  { name := "Modal Staff"
    types := #[.artifact]
    activatedAbilities := #[mrModalActivatedAbility] }

private def mrModalTrigger : TriggeredAbility :=
  TriggeredAbility.mkModal (.createTokens .you) mrThreeModeSpec.modes

private def mrCreatureCard : CardDef :=
  { name := "Runeclaw Bear"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def mrArtifactCard : CardDef :=
  { name := "Darksteel Relic"
    types := #[.artifact] }

private def mrCreatureA : GameObject :=
  { id := ⟨1⟩
    printed := mrCreatureCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    timestamp := 1 }

private def mrCreatureB : GameObject :=
  { id := ⟨2⟩
    printed := mrCreatureCard
    owner := ⟨1⟩
    controller := some ⟨1⟩
    defaultController := some ⟨1⟩
    zone := .battlefield
    timestamp := 2 }

private def mrSpellObj : GameObject :=
  { id := ⟨10⟩
    printed := mrThreeModeSpellCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    timestamp := 10 }

private def mrActivatedObj : GameObject :=
  { id := ⟨11⟩
    printed := mrModalActivatedCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    timestamp := 11
    abilityEffect := some mrModeDestroyCreature }

private def mrTriggeredObj : GameObject :=
  { id := ⟨12⟩
    printed := mrArtifactCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    timestamp := 12
    abilityEffect := some mrModeGainLifePlayer
    triggeredAbility := some mrModalTrigger }

private def mkMrGame (objs : Array GameObject) (stk : Array StackEntry)
    (pend : Pending := .none)
    (tasks : Array TaskFrame := #[.driver (.receivePriority ⟨0⟩ .afterSba)]) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    objects := objs
    stack := stk
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain
    pending := pend
    nextObjectId := 100
    tasks := tasks }

private theorem mkMrGame_players_aligned (objs : Array GameObject) (stk : Array StackEntry)
    (pend : Pending) (tasks : Array TaskFrame) :
    PlayerSeatsAligned (mkMrGame objs stk pend tasks).players := by
  intro i hi
  change i < 2 at hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => omega

private theorem objectId_beq_eq (a b : Nat) :
    (({ raw := a } : ObjectId) == { raw := b }) = (a == b) := rfl

private theorem expandEachOpponentEffect_of_static_mr (g : Game) (p : PlayerId) (m : Effect)
    (sid src : Option ObjectId)
    (hno : (m.targets.slots.any fun s => s.forEach?.isSome || s.xBound?.isSome) = false) :
    g.expandEachOpponentEffect p m sid (sourceId := src) = m := by
  unfold expandEachOpponentEffect
  simp only [hno, Bool.not_false, ↓reduceIte]

private theorem mrThreeModeSpellCard_spellEffect :
    mrThreeModeSpellCard.spellEffect = some { body := .chooseModes mrThreeModeSpec } := by
  unfold CardDef.spellEffect
  simp [mrThreeModeSpellCard]

private theorem mrSpellObj_noX_if (g : Game) (h : g.chosenXOf? ⟨10⟩ = none) :
    (if mrSpellObj.zone == .stack then
      mrSpellObj.chosenX.orElse (fun _ => g.chosenXOf? mrSpellObj.id)
     else none) = none := by
  have hzz : (mrSpellObj.zone == .stack) = true := rfl
  simp only [hzz, ↓reduceIte]
  change g.chosenXOf? ⟨10⟩ = none
  exact h

private theorem mrSpellObj_noX2 (g : Game) (h : g.chosenXOf? ⟨10⟩ = none) :
    (mrSpellObj.chosenX.orElse (fun _ => g.chosenXOf? mrSpellObj.id)).orElse
      (fun _ => mrSpellObj.sourceId.bind (fun sid =>
        (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))) = none := by
  change (g.chosenXOf? ⟨10⟩).orElse (fun _ => none) = none
  rw [h]; rfl

/-- Concrete Witness 1 (CR 115.8 sentence 1 & untargeted mode):
A three-mode instant spell (`destroy target creature` / `target player gains 3
life` / `draw a card`) has distinct `targetSpecOf` values across its modes
(`TargetSpec.creature` vs `TargetSpec.player` vs `TargetSpec.none`), and
`execStack .chooseNewTargets` is an exact no-op when the untargeted mode (mode
2) was chosen. -/
theorem concrete_modal_spell_different_mode_targetSpecs_witness :
    mrThreeModeSpellCard.isModal = true ∧
    mrThreeModeSpellCard.modes.size = 3 ∧
    let e0 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
    let e1 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
    let e2 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[], chosenMode := some 2 }
    let g0 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e0]
    let g1 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e1]
    let g2 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e2]
    g0.targetSpecOf mrSpellObj = TargetSpec.creature ∧
    g1.targetSpecOf mrSpellObj = TargetSpec.player ∧
    g0.targetSpecOf mrSpellObj ≠ g1.targetSpecOf mrSpellObj ∧
    g2.targetSpecOf mrSpellObj = TargetSpec.none ∧
    g2.execStack { controller := ⟨0⟩, sourceId := some ⟨10⟩ } (.chooseNewTargets .this true none) = g2 := by
  have hism : mrThreeModeSpellCard.isModal = true :=
    CardDef.isModal_of_chooseModes mrThreeModeSpellCard mrThreeModeSpec mrThreeModeSpellCard_spellEffect rfl
  have hmodes : mrThreeModeSpellCard.modes = mrThreeModeSpec.modes :=
    CardDef.modes_of_chooseModes mrThreeModeSpellCard mrThreeModeSpec mrThreeModeSpellCard_spellEffect
  have hfindSpell : ∀ (stk : Array StackEntry),
      (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] stk).findObject? ⟨10⟩ = some mrSpellObj := by
    intro stk
    simp [findObject?, Game.findObjectIdx?, mkMrGame, Array.findIdx?, Array.findIdx?.loop,
      mrCreatureA, mrCreatureB, mrSpellObj, objectId_beq_eq]
  have hnoX : ∀ (stk : Array StackEntry),
      (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] stk).chosenXOf? ⟨10⟩ = none := fun stk =>
    chosenXOf?_none_of_no_cast_events _ ⟨10⟩ (by rw [hfindSpell stk]; rfl) rfl
  have hbc0 := baseCard_clean_stack (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
      #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }]) mrSpellObj rfl rfl rfl
  have hbc1 := baseCard_clean_stack (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
      #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }]) mrSpellObj rfl rfl rfl
  have hdiff01 := targetSpecOf_modal_spell_diff_modes
    (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
      #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }])
    (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
      #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }])
    mrSpellObj
    { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
    { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
    0 1 mrModeDestroyCreature mrModeGainLifePlayer
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [hbc0]; exact hism) (by rw [hbc1]; exact hism)
    (by rw [hbc0]; dsimp only [mrSpellObj]; rw [hmodes]; rfl)
    (by rw [hbc1]; dsimp only [mrSpellObj]; rw [hmodes]; rfl)
    (evalLayer3_clean _ _ rfl) (evalLayer3_clean _ _ rfl)
    rfl rfl rfl rfl
    (by simp [wasBargained, GameEvent.wasBargained, mkMrGame])
    (by simp [wasBargained, GameEvent.wasBargained, mkMrGame])
    (mrSpellObj_noX_if _ (hnoX _)) (mrSpellObj_noX_if _ (hnoX _))
    (mrSpellObj_noX2 _ (hnoX _)) (mrSpellObj_noX2 _ (hnoX _))
    (fun p sid src => expandEachOpponentEffect_of_static_mr _ p mrModeDestroyCreature sid src
      (by simp [mrModeDestroyCreature, TargetSpec.creature, TargetSpec.ofDomain, TargetSpec.single]))
    (fun p sid src => expandEachOpponentEffect_of_static_mr _ p mrModeGainLifePlayer sid src
      (by simp [mrModeGainLifePlayer, TargetSpec.player, TargetSpec.ofDomain, TargetSpec.single]))
    (staticTargetSpec_ofDomain .creature) (staticTargetSpec_ofDomain .anyPlayer)
    (by
      intro heq
      have h0 : (mrModeDestroyCreature.targets.slots[0]?.map (·.domain)) =
          (mrModeGainLifePlayer.targets.slots[0]?.map (·.domain)) := by
        rw [heq]
      simp [mrModeDestroyCreature, mrModeGainLifePlayer, TargetSpec.creature, TargetSpec.player,
        TargetSpec.ofDomain, TargetSpec.single, TargetDomain.creature, TargetDomain.anyPlayer] at h0)
  refine ⟨hism, by rw [hmodes]; rfl, hdiff01.1, hdiff01.2.1, hdiff01.2.2, ?_, ?_⟩
  · have hbc := baseCard_clean_stack (mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
        #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[], chosenMode := some 2 }]) mrSpellObj rfl rfl rfl
    exact targetSpecOf_modal_spell_single _ mrSpellObj _ 2 mrModeDrawCard
      rfl rfl rfl rfl rfl rfl rfl (by rw [hbc]; exact hism)
      (by rw [hbc]; dsimp only [mrSpellObj]; rw [hmodes]; rfl)
      (evalLayer3_clean _ _ rfl) rfl rfl (by simp [wasBargained, GameEvent.wasBargained, mkMrGame])
      (mrSpellObj_noX_if _ (hnoX _))
      (mrSpellObj_noX2 _ (hnoX _))
      (fun p sid src => expandEachOpponentEffect_of_static_mr _ p mrModeDrawCard sid src
        (by simp [mrModeDrawCard, TargetSpec.none]))
      staticTargetSpec_none
  · let g2 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj]
      #[{ objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[], chosenMode := some 2 }]
    have hlive10 : g2.findLiveSourceObject? ⟨10⟩ = some mrSpellObj := by
      unfold findLiveSourceObject?
      rw [hfindSpell]
      rfl
    have hlkiEmpty : g2.currentTriggerLkiObjects = #[] := rfl
    have hres : resolveLiveObjects g2 (interpEnv g2 { controller := ⟨0⟩, sourceId := some ⟨10⟩ }) .this = #[mrSpellObj] := by
      unfold resolveLiveObjects EvalExpr.evalObjects
      change Array.filterMap ObjectView.live?
        (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g2 (interpEnv g2 { controller := ⟨0⟩, sourceId := some ⟨10⟩ }) .this) = #[mrSpellObj]
      unfold EvalExpr.resolveRefViewsWith EvalExpr.resolveObjectView? EvalExpr.boardState
      dsimp only [EvalExpr.fullOps, interpEnv, EvalEnv.ofInterpCtx]
      simp [hlive10, hlkiEmpty, ObjectView.live?]
    apply execStack_chooseNewTargets_untargeted_mode_noop g2 { controller := ⟨0⟩, sourceId := some ⟨10⟩ } .this true
    · rfl
    · rw [hres]; rfl
    · rw [hres]
      simp [g2, mkMrGame, stackEntry?, mrSpellObj, objectId_beq_eq]

/-- Concrete Witness 2 (CR 115.8 end-to-end public `Game.applyAction` + real
`finishResolutionChoice` trampoline):
On a modal spell whose chosen mode is Mode 1 (`target player gains 3 life`,
initially targeting Alice `⟨0⟩`):
1. `announceMode ⟨0⟩ 0` is rejected with `"Not time to choose a mode (CR 601.2b)"`.
2. `applyAction ⟨0⟩ (.chooseMode 2)` is rejected with `"Illegal target (CR 601.2c)"`.
3. `applyAction ⟨0⟩ .accept` fails (`isOk = false`).
4. `applyAction ⟨0⟩ .decline` completes through the real `finishResolutionChoice`
   trampoline to a post-action state with `pending = .none`, `StackModesPreserved`,
   and `chosenMode = some 1`, `extraModes = #[]`. -/
theorem concrete_modal_spell_retarget_endToEnd_witness :
    let e1 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
    let g := mkMrGame #[mrSpellObj] #[e1]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
    g.announceMode ⟨0⟩ 0 = .error "Not time to choose a mode (CR 601.2b)" ∧
    g.applyAction ⟨0⟩ (.chooseMode 2) = .error "Illegal target (CR 601.2c)" ∧
    (g.applyAction ⟨0⟩ .accept).isOk = false ∧
    ∃ gFinal,
      g.applyAction ⟨0⟩ .decline = .ok gFinal ∧
      StackModesPreserved g gFinal ∧
      gFinal.pending = .none ∧
      (gFinal.stackEntry? ⟨10⟩).map (·.chosenMode) = some (some 1) ∧
      (gFinal.stackEntry? ⟨10⟩).map (·.extraModes) = some #[] := by
  let e1 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
  let g := mkMrGame #[mrSpellObj] #[e1]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
  have hpend : g.pending = .resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false) := rfl
  have hover : g.over = false := rfl
  have hlive : g.stillInGame ⟨0⟩ = true := rfl
  have hdec : g.decidesFor ⟨0⟩ ⟨0⟩ = true := rfl
  have hgFind10 : g.findObjectIdx? ⟨10⟩ = some 0 := by
    simp [g, mkMrGame, Game.findObjectIdx?, Array.findIdx?, Array.findIdx?.loop, mrSpellObj, objectId_beq_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact announceMode_retarget_error g ⟨0⟩ ⟨0⟩ 0 #[⟨10⟩] 0 #[] true false hpend
  · exact applyAction_chooseMode_retarget_ge_players_error g ⟨0⟩ ⟨0⟩ 2 #[⟨10⟩] ⟨10⟩ 0 #[] true false
      hover hpend hlive hdec rfl (by decide)
  · rw [applyAction_retarget_reduce g ⟨0⟩ ⟨0⟩ .accept #[⟨10⟩] 0 #[] true false trivial hover hpend hlive hdec]
    exact applyActionFor_accept_retarget_error g ⟨0⟩ #[⟨10⟩] 0 #[] true false ⟨10⟩ hpend rfl
  · let g0 : Game := { g with taskInsertBase := some g.tasks.size }
    let g1 : Game := g0.change (.pending .none)
    let gMid : Game := advanceRetargetCommit g1 #[⟨10⟩] #[.player ⟨0⟩] true false
    let gFinal : Game :=
      { gMid.finishResolutionChoice with
        taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gMid.finishResolutionChoice.tasks) }
    have hbf1 : batchStableFields g1 = { batchStableFields g with pending := .none } :=
      change_pending_batchStableFields g0 .none
    have hstk1 : g1.stack = g.stack := congrArg BatchStableFields.stack hbf1
    have hst1 : g1.stackEntry? ⟨10⟩ = some e1 := by unfold stackEntry?; rw [hstk1]; rfl
    have hstep : g.applyAction ⟨0⟩ .decline = .ok gFinal := by
      rw [applyAction_retarget_reduce g ⟨0⟩ ⟨0⟩ .decline #[⟨10⟩] 0 #[] true false trivial hover hpend hlive hdec,
        applyActionFor_decline_retarget_eq g ⟨0⟩ ⟨0⟩ #[⟨10⟩] 0 #[] true false hpend,
        answerResolutionChoice_retarget_reduce g ⟨0⟩ #[⟨10⟩] 0 #[] true false .decline hpend]
      apply withFreshTaskScopeM_ok_mr g gMid.finishResolutionChoice
      change retargetStackObjectAtSlot g1 ⟨0⟩ #[⟨10⟩] 0 #[] true .decline false = .ok gMid.finishResolutionChoice
      unfold retargetStackObjectAtSlot
      have h0 : (#[⟨10⟩] : Array ObjectId)[0]? = some ⟨10⟩ := rfl
      have hrest : (#[⟨10⟩] : Array ObjectId).extract 1 (#[⟨10⟩] : Array ObjectId).size = #[] := rfl
      simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, hst1,
        Option.map_some, Option.getD_some, pure, Except.pure]
      have hadv := advanceRetarget_final_eq g1 ⟨0⟩ #[⟨10⟩] 0 1 #[.player ⟨0⟩] true false (Nat.le_refl 1) (by rw [hrest]; rfl)
      exact congrArg Except.ok hadv
    have h1Raw : g1.objects = g.objects ∧ g1.activeEffects = g.activeEffects ∧
        g1.waitingTriggers = g.waitingTriggers ∧ g1.players = g.players := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
        unfold applyChange
        dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
          updatePhasedOutTracking, pushEvent]; rfl
      · unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_proj_mr (·.activeEffects) (fun _ _ _ _ _ _ _ => rfl)]; rfl
      · unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_proj_mr (·.waitingTriggers) (fun _ _ _ _ _ _ _ => rfl)]; rfl
      · unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_proj_mr (·.players) (fun _ _ _ _ _ _ _ => rfl)]; rfl
    have hmidEq : gMid = g1 := by
      unfold gMid advanceRetargetCommit
      have h0 : (#[⟨10⟩] : Array ObjectId)[0]? = some ⟨10⟩ := rfl
      have hfind1 : g1.findObject? ⟨10⟩ = some mrSpellObj := by
        have hp := change_pending_preserves_modes g0 .none
        unfold findObject?; rw [← hp.findObjectIdx? ⟨10⟩]
        change (match g.findObjectIdx? ⟨10⟩ with | some idx => g1.objects[idx]? | none => none) = some mrSpellObj
        rw [hgFind10, h1Raw.1]; rfl
      have hsame : (#[Target.player ⟨0⟩] == #[Target.player ⟨0⟩]) = true := rfl
      simp only [h0, hst1, hfind1]
      dsimp only [e1]
      simp only [hsame, Bool.or_true, ↓reduceIte]
    have hbfMid : batchStableFields gMid = { batchStableFields g with pending := .none } := by
      rw [hmidEq, hbf1]
    have hready : AfterSbaPriorityReady gMid ⟨0⟩ := by
      have hraw : gMid.objects = g.objects ∧ gMid.activeEffects = g.activeEffects ∧
          gMid.waitingTriggers = g.waitingTriggers ∧ gMid.players = g.players := by
        rw [hmidEq]; exact h1Raw
      refine
        { over_false := (congrArg BatchStableFields.over hbfMid).trans rfl
          pending_none := congrArg BatchStableFields.pending hbfMid
          proposed_none := (congrArg BatchStableFields.proposedSpell hbfMid).trans rfl
          tasks_eq := (congrArg BatchStableFields.tasks hbfMid).trans rfl
          conts_all_empty := fun f hf => by
            have hc : gMid.continuations = #[] := congrArg BatchStableFields.continuations hbfMid
            rw [hc] at hf; simp at hf
          stops_empty := (congrArg BatchStableFields.taskStopDepths hbfMid).trans rfl
          waiting_empty := hraw.2.2.1
          no_trig_targets := by
            have hstk : gMid.stack = g.stack := congrArg BatchStableFields.stack hbfMid
            unfold triggerNeedingTargets
            rw [hstk, ← Array.find?_toList, List.find?_eq_none]
            intro e he
            have heEq : e = e1 := by simpa [g, mkMrGame] using he
            subst heEq
            have hfo : gMid.findObject? ⟨10⟩ = some mrSpellObj := by
              have hpres := StackModesPreserved.of_fields
                (congrArg BatchStableFields.stack hbfMid).symm
                (congrArg BatchStableFields.objViews hbfMid).symm
                (congrArg BatchStableFields.objIndex hbfMid).symm
              unfold findObject?; rw [← hpres.findObjectIdx? ⟨10⟩, hgFind10, hraw.1]; rfl
            dsimp only [e1]
            rw [hfo]
            intro h; cases h
          players_aligned := by rw [hraw.2.2.2]; exact mkMrGame_players_aligned _ _ _ _
          no_bf_triggers := fun st o hobjs _ hix hbf => by
            have hobjs' : st.objects = #[mrSpellObj] := hobjs.trans hraw.1
            have hcnt : st.stateIndex.objCount = 0 :=
              (congrArg ObjIndexView.objCount hix).trans (congrArg (ObjIndexView.objCount ∘ BatchStableFields.objIndex) hbfMid)
            unfold battlefield zoneObjects at hbf
            dsimp only at hbf
            rw [hcnt, hobjs'] at hbf
            have hne : (0 == (#[mrSpellObj] : Array GameObject).size) = false := rfl
            have hfilt : (((#[mrSpellObj] : Array GameObject).filter (fun x => x.zone.kind == .battlefield)).filter (!·.status.phasedOut)) = #[] := rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hfilt] at hbf
            exact absurd hbf (by simp) }
    have htr := finishResolutionChoice_afterSba_preserves_modes gMid ⟨0⟩ hready
    have hpresG : StackModesPreserved g gMid :=
      StackModesPreserved.of_fields
        (congrArg BatchStableFields.stack hbfMid).symm
        (congrArg BatchStableFields.objViews hbfMid).symm
        (congrArg BatchStableFields.objIndex hbfMid).symm
    have hpresFinal : StackModesPreserved g gFinal :=
      (hpresG.trans htr.1).trans (StackModesPreserved.of_fields rfl rfl rfl)
    have hstkFinal : gFinal.stack = g.stack :=
      htr.2.1.trans (congrArg BatchStableFields.stack hbfMid)
    refine ⟨gFinal, hstep, hpresFinal, htr.2.2, ?_, ?_⟩
    · unfold stackEntry?; rw [hstkFinal]; rfl
    · unfold stackEntry?; rw [hstkFinal]; rfl

/-- Concrete Witness 3 (CR 115.8 bidirectional cross-mode target rejection +
same-mode retargeting):
1. Under Mode 0 (`TargetSpec.creature`), attempting to retarget onto a player
   via `Action.chooseMode 1` (legal under Mode 1!) is rejected through
   `Game.applyAction` with `"Illegal target (CR 601.2c)"`.
2. Under Mode 1 (`TargetSpec.player`), attempting to retarget onto a creature
   via `Action.choosePermanents #[⟨1⟩]` (legal under Mode 0!) is rejected
   through `Game.applyAction` with `"Illegal target (CR 601.2c)"`.
3. Under Mode 0, `setStackEntryTargets ⟨10⟩ #[.permanent ⟨2⟩]` updates targets
   from Bear A (`⟨1⟩`) to Bear B (`⟨2⟩`) while preserving `chosenMode = some 0`
   and `extraModes = #[]`. -/
theorem concrete_cross_mode_target_rejection_witness :
    let e0 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
    let e1 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
    let g0 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e0]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
    let g1 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e1]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
    g0.applyAction ⟨0⟩ (.chooseMode 1) = .error "Illegal target (CR 601.2c)" ∧
    g1.applyAction ⟨0⟩ (.choosePermanents #[⟨1⟩]) = .error "Illegal target (CR 601.2c)" ∧
    let gRet := g0.setStackEntryTargets ⟨10⟩ #[.permanent ⟨2⟩]
    (gRet.stackEntry? ⟨10⟩).map (·.targets) = some #[.permanent ⟨2⟩] ∧
    (gRet.stackEntry? ⟨10⟩).map (fun e => (e.chosenMode, e.extraModes)) = some (some 0, #[]) := by
  let e0 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
  let e1 : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
  let g0 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e0]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
  let g1 := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[e1]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true false))
  have hism : mrThreeModeSpellCard.isModal = true :=
    CardDef.isModal_of_chooseModes mrThreeModeSpellCard mrThreeModeSpec mrThreeModeSpellCard_spellEffect rfl
  have hmodes : mrThreeModeSpellCard.modes = mrThreeModeSpec.modes :=
    CardDef.modes_of_chooseModes mrThreeModeSpellCard mrThreeModeSpec mrThreeModeSpellCard_spellEffect
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [applyAction_retarget_reduce g0 ⟨0⟩ ⟨0⟩ (.chooseMode 1) #[⟨10⟩] 0 #[] true false trivial rfl rfl rfl rfl,
      applyActionFor_chooseMode_retarget_eq g0 ⟨0⟩ ⟨0⟩ 1 #[⟨10⟩] 0 #[] true false rfl,
      answerResolutionChoice_retarget_reduce g0 ⟨0⟩ #[⟨10⟩] 0 #[] true false (.mode 1) rfl]
    let g0a : Game := { g0 with taskInsertBase := some g0.tasks.size }
    let g0b : Game := g0a.change (.pending .none)
    have hbf0 : batchStableFields g0b = { batchStableFields g0 with pending := .none } :=
      change_pending_batchStableFields g0a .none
    have hpres0 : StackModesPreserved g0 g0b :=
      StackModesPreserved.of_fields (congrArg BatchStableFields.stack hbf0).symm
        (congrArg BatchStableFields.objViews hbf0).symm (congrArg BatchStableFields.objIndex hbf0).symm
    have hobjs0 : g0b.objects = g0.objects := by
      unfold g0b change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking, pushEvent]; rfl
    have hae0 : g0b.activeEffects = #[] := by
      unfold g0b change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.activeEffects) (fun _ _ _ _ _ _ _ => rfl)]; rfl
    have hprop0 : g0b.proposedSpell = none := congrArg BatchStableFields.proposedSpell hbf0
    have hstk0 : g0b.stack = g0.stack := congrArg BatchStableFields.stack hbf0
    have hobj0 : g0b.findObject? ⟨10⟩ = some mrSpellObj := by
      unfold findObject?; rw [← hpres0.findObjectIdx? ⟨10⟩, hobjs0]
      simp [g0, mkMrGame, Game.findObjectIdx?, Array.findIdx?, Array.findIdx?.loop,
        mrCreatureA, mrCreatureB, mrSpellObj, objectId_beq_eq]
    have hse0 : g0b.stackEntry? ⟨10⟩ = some e0 := by unfold stackEntry?; rw [hstk0]; rfl
    have hbc0 : g0b.baseCard mrSpellObj = mrThreeModeSpellCard := baseCard_clean_stack g0b mrSpellObj rfl rfl hae0
    have hev0 : g0b.events = #[.engine g0a.turnNumber (.pending .none)] :=
      change_pending_events_eq g0a .none
    have hnoX0 : g0b.chosenXOf? ⟨10⟩ = none :=
      chosenXOf?_none_of_no_cast_events g0b ⟨10⟩ (by rw [hobj0]; rfl) (by rw [hev0]; rfl)
    have hspec0 : g0b.targetSpecOf mrSpellObj = TargetSpec.creature :=
      targetSpecOf_modal_spell_single g0b mrSpellObj e0 0 mrModeDestroyCreature
        rfl rfl rfl (by simp [hprop0]) hse0 rfl rfl (by rw [hbc0]; exact hism) (by rw [hbc0, hmodes]; rfl)
        (evalLayer3_clean g0b mrSpellObj hae0) rfl (by simp [hprop0]; rfl)
        (by simp [hprop0]; unfold wasBargained GameEvent.wasBargained; rw [hev0]; simp [GameEvent.change])
        (mrSpellObj_noX_if g0b hnoX0)
        (mrSpellObj_noX2 g0b hnoX0)
        (fun p sid src => expandEachOpponentEffect_of_static_mr g0b p mrModeDestroyCreature sid src
          (by simp [mrModeDestroyCreature, TargetSpec.creature, TargetSpec.ofDomain, TargetSpec.single]))
        (staticTargetSpec_ofDomain .creature)
    have hpsz0 : g0b.players.size = 2 := congrArg BatchStableFields.playersSize hbf0
    have herr := retargetStackObjectAtSlot_illegal_for_chosen_mode_strict_error g0b ⟨0⟩ #[⟨10⟩] ⟨10⟩
      0 #[] false (.mode 1) (.player ⟨1⟩) mrSpellObj e0
      rfl trivial
      (retargetAnswerToTarget?_mode_lt g0b 1 (by omega))
      hobj0 hse0 (by decide)
      (by rw [hspec0]; exact not_mem_legalTargetsForSlot_creature_player g0b _ _ _ _ ⟨1⟩)
    exact withFreshTaskScopeM_error_mr g0 "Illegal target (CR 601.2c)" _ herr
  · rw [applyAction_retarget_reduce g1 ⟨0⟩ ⟨0⟩ (.choosePermanents #[⟨1⟩]) #[⟨10⟩] 0 #[] true false trivial rfl rfl rfl rfl,
      applyActionFor_choosePermanents_retarget_eq g1 ⟨0⟩ ⟨0⟩ #[⟨1⟩] #[⟨10⟩] 0 #[] true false rfl,
      answerResolutionChoice_retarget_reduce g1 ⟨0⟩ #[⟨10⟩] 0 #[] true false (.objects #[⟨1⟩]) rfl]
    let g1a : Game := { g1 with taskInsertBase := some g1.tasks.size }
    let g1b : Game := g1a.change (.pending .none)
    have hbf1 : batchStableFields g1b = { batchStableFields g1 with pending := .none } :=
      change_pending_batchStableFields g1a .none
    have hpres1 : StackModesPreserved g1 g1b :=
      StackModesPreserved.of_fields (congrArg BatchStableFields.stack hbf1).symm
        (congrArg BatchStableFields.objViews hbf1).symm (congrArg BatchStableFields.objIndex hbf1).symm
    have hobjs1 : g1b.objects = g1.objects := by
      unfold g1b change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking, pushEvent]; rfl
    have hae1 : g1b.activeEffects = #[] := by
      unfold g1b change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_mr (·.activeEffects) (fun _ _ _ _ _ _ _ => rfl)]; rfl
    have hprop1 : g1b.proposedSpell = none := congrArg BatchStableFields.proposedSpell hbf1
    have hstk1 : g1b.stack = g1.stack := congrArg BatchStableFields.stack hbf1
    have hobj1 : g1b.findObject? ⟨10⟩ = some mrSpellObj := by
      unfold findObject?; rw [← hpres1.findObjectIdx? ⟨10⟩, hobjs1]
      simp [g1, mkMrGame, Game.findObjectIdx?, Array.findIdx?, Array.findIdx?.loop,
        mrCreatureA, mrCreatureB, mrSpellObj, objectId_beq_eq]
    have hse1 : g1b.stackEntry? ⟨10⟩ = some e1 := by unfold stackEntry?; rw [hstk1]; rfl
    have hbf1A : g1b.findObject? ⟨1⟩ = some mrCreatureA := by
      unfold findObject?; rw [← hpres1.findObjectIdx? ⟨1⟩, hobjs1]
      simp [g1, mkMrGame, Game.findObjectIdx?, Array.findIdx?, Array.findIdx?.loop,
        mrCreatureA, mrCreatureB, mrSpellObj, objectId_beq_eq]
    have hbc1 : g1b.baseCard mrSpellObj = mrThreeModeSpellCard := baseCard_clean_stack g1b mrSpellObj rfl rfl hae1
    have hev1 : g1b.events = #[.engine g1a.turnNumber (.pending .none)] :=
      change_pending_events_eq g1a .none
    have hnoX1 : g1b.chosenXOf? ⟨10⟩ = none :=
      chosenXOf?_none_of_no_cast_events g1b ⟨10⟩ (by rw [hobj1]; rfl) (by rw [hev1]; rfl)
    have hspec1 : g1b.targetSpecOf mrSpellObj = TargetSpec.player :=
      targetSpecOf_modal_spell_single g1b mrSpellObj e1 1 mrModeGainLifePlayer
        rfl rfl rfl (by simp [hprop1]) hse1 rfl rfl (by rw [hbc1]; exact hism) (by rw [hbc1, hmodes]; rfl)
        (evalLayer3_clean g1b mrSpellObj hae1) rfl (by simp [hprop1]; rfl)
        (by simp [hprop1]; unfold wasBargained GameEvent.wasBargained; rw [hev1]; simp [GameEvent.change])
        (mrSpellObj_noX_if g1b hnoX1)
        (mrSpellObj_noX2 g1b hnoX1)
        (fun p sid src => expandEachOpponentEffect_of_static_mr g1b p mrModeGainLifePlayer sid src
          (by simp [mrModeGainLifePlayer, TargetSpec.player, TargetSpec.ofDomain, TargetSpec.single]))
        (staticTargetSpec_ofDomain .anyPlayer)
    have herr := retargetStackObjectAtSlot_illegal_for_chosen_mode_strict_error g1b ⟨0⟩ #[⟨10⟩] ⟨10⟩
      0 #[] false (.objects #[⟨1⟩]) (.permanent ⟨1⟩) mrSpellObj e1
      rfl (by decide)
      (retargetAnswerToTarget?_objects_single_bf g1b ⟨1⟩ mrCreatureA hbf1A rfl)
      hobj1 hse1 (by decide)
      (by rw [hspec1]; exact not_mem_legalTargetsForSlot_player_permanent g1b _ _ _ _ ⟨1⟩)
    exact withFreshTaskScopeM_error_mr g1 "Illegal target (CR 601.2c)" _ herr
  · have hidx0 : g0.stack.findIdx? (·.objectId == ⟨10⟩) = some 0 := by
      simp [g0, mkMrGame, e0, Array.findIdx?, Array.findIdx?.loop, objectId_beq_eq]
    unfold stackEntry?
    rw [setStackEntryTargets_stack g0 ⟨10⟩ #[.permanent ⟨2⟩],
      applyCastTargetedEvent_stack_some g0 ⟨10⟩ #[.permanent ⟨2⟩] #[] _ 0 hidx0]
    rfl
  · exact ((setStackEntryTargets_preserves_modes g0 ⟨10⟩ #[.permanent ⟨2⟩]).stackEntry?_modes ⟨10⟩).symm

/-- Concrete Witness 4 (CR 115.8 modal activated & triggered abilities):
1. Both `mrModalActivatedAbility` and `mrModalTrigger` are modal with 3 modes.
2. `targetSpecOf` resolves from `abilityEffect` to `TargetSpec.creature` for
   `mrActivatedObj` and `TargetSpec.player` for `mrTriggeredObj`.
3. Retargeting `mrTriggeredObj` via `setStackEntryTargets ⟨12⟩ #[.player ⟨1⟩]`
   updates `targets` while preserving `chosenMode = some 1`, `extraModes = #[]`,
   `abilityEffect = some mrModeGainLifePlayer`, and `triggeredAbility = some mrModalTrigger`,
   and attempting to retarget `mrTriggeredObj` onto Bear A (`⟨1⟩`, Mode 0's domain)
   is rejected through `Game.applyAction` with `"Illegal target (CR 601.2c)"`. -/
theorem concrete_modal_activated_and_triggered_ability_witness :
    mrModalActivatedAbility.isModal = true ∧
    mrModalTrigger.isModal = true ∧
    let eAct : StackEntry := { objectId := ⟨11⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
    let eTrg : StackEntry := { objectId := ⟨12⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
    let g := mkMrGame #[mrCreatureA, mrActivatedObj, mrTriggeredObj] #[eAct, eTrg]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨12⟩] 0 #[] true false))
    g.targetSpecOf mrActivatedObj = TargetSpec.creature ∧
    g.targetSpecOf mrTriggeredObj = TargetSpec.player ∧
    g.applyAction ⟨0⟩ (.choosePermanents #[⟨1⟩]) = .error "Illegal target (CR 601.2c)" ∧
    let gRet := g.setStackEntryTargets ⟨12⟩ #[.player ⟨1⟩]
    (gRet.stackEntry? ⟨12⟩).map (·.targets) = some #[.player ⟨1⟩] ∧
    (gRet.stackEntry? ⟨12⟩).map (fun e => (e.chosenMode, e.extraModes)) = some (some 1, #[]) ∧
    (gRet.findObject? ⟨12⟩).map (·.abilityEffect) = some (some mrModeGainLifePlayer) ∧
    (gRet.findObject? ⟨12⟩).map (·.triggeredAbility) = some (some mrModalTrigger) := by
  let eAct : StackEntry := { objectId := ⟨11⟩, controller := ⟨0⟩, targets := #[.permanent ⟨1⟩], chosenMode := some 0 }
  let eTrg : StackEntry := { objectId := ⟨12⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }
  let g := mkMrGame #[mrCreatureA, mrActivatedObj, mrTriggeredObj] #[eAct, eTrg]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨12⟩] 0 #[] true false))
  have hfind11 : g.findObject? ⟨11⟩ = some mrActivatedObj := by
    simp [findObject?, Game.findObjectIdx?, g, mkMrGame, Array.findIdx?, Array.findIdx?.loop,
      mrCreatureA, mrActivatedObj, mrTriggeredObj, objectId_beq_eq]
  have hfind12 : g.findObject? ⟨12⟩ = some mrTriggeredObj := by
    simp [findObject?, Game.findObjectIdx?, g, mkMrGame, Array.findIdx?, Array.findIdx?.loop,
      mrCreatureA, mrActivatedObj, mrTriggeredObj, objectId_beq_eq]
  have hfind1 : g.findObject? ⟨1⟩ = some mrCreatureA := by
    simp [findObject?, Game.findObjectIdx?, g, mkMrGame, Array.findIdx?, Array.findIdx?.loop,
      mrCreatureA, mrActivatedObj, mrTriggeredObj, objectId_beq_eq]
  refine ⟨ActivatedAbility.isModal_of_chooseModes mrModalActivatedAbility mrThreeModeSpec rfl (by decide) rfl,
    TriggeredAbility.isModal_of_chooseModes mrModalTrigger mrThreeModeSpec rfl (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnoX11 : g.chosenXOf? ⟨11⟩ = none :=
      chosenXOf?_none_of_no_cast_events g ⟨11⟩ (by simp [hfind11, mrActivatedObj]) rfl
    exact targetSpecOf_abilityEffect g mrActivatedObj mrModeDestroyCreature rfl rfl
      (staticTargetSpec_ofDomain .creature) (by simp [mrActivatedObj, hnoX11])
  · have hnoX12 : g.chosenXOf? ⟨12⟩ = none :=
      chosenXOf?_none_of_no_cast_events g ⟨12⟩ (by simp [hfind12, mrTriggeredObj]) rfl
    exact targetSpecOf_abilityEffect g mrTriggeredObj mrModeGainLifePlayer rfl rfl
      (staticTargetSpec_ofDomain .anyPlayer) (by simp [mrTriggeredObj, hnoX12])
  · rw [applyAction_retarget_reduce g ⟨0⟩ ⟨0⟩ (.choosePermanents #[⟨1⟩]) #[⟨12⟩] 0 #[] true false trivial rfl rfl rfl rfl,
      applyActionFor_choosePermanents_retarget_eq g ⟨0⟩ ⟨0⟩ #[⟨1⟩] #[⟨12⟩] 0 #[] true false rfl,
      answerResolutionChoice_retarget_reduce g ⟨0⟩ #[⟨12⟩] 0 #[] true false (.objects #[⟨1⟩]) rfl]
    let g0 : Game := { g with taskInsertBase := some g.tasks.size }
    let g1 : Game := g0.change (.pending .none)
    have hbf1 : batchStableFields g1 = { batchStableFields g with pending := .none } :=
      change_pending_batchStableFields g0 .none
    have hpres1 : StackModesPreserved g g1 :=
      StackModesPreserved.of_fields (congrArg BatchStableFields.stack hbf1).symm
        (congrArg BatchStableFields.objViews hbf1).symm (congrArg BatchStableFields.objIndex hbf1).symm
    have hobjs1 : g1.objects = g.objects := by
      unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking, pushEvent]; rfl
    have hprop1 : g1.proposedSpell = none := congrArg BatchStableFields.proposedSpell hbf1
    have hstk1 : g1.stack = g.stack := congrArg BatchStableFields.stack hbf1
    have hobj1 : g1.findObject? ⟨12⟩ = some mrTriggeredObj := by
      unfold findObject?; rw [← hpres1.findObjectIdx? ⟨12⟩, hobjs1]; exact hfind12
    have hse1 : g1.stackEntry? ⟨12⟩ = some eTrg := by unfold stackEntry?; rw [hstk1]; rfl
    have hbf1A : g1.findObject? ⟨1⟩ = some mrCreatureA := by
      unfold findObject?; rw [← hpres1.findObjectIdx? ⟨1⟩, hobjs1]; exact hfind1
    have hnoX1 : g1.chosenXOf? ⟨12⟩ = none :=
      chosenXOf?_none_of_no_cast_events g1 ⟨12⟩ (by simp [hobj1, mrTriggeredObj]) rfl
    have hspec1 : g1.targetSpecOf mrTriggeredObj = TargetSpec.player :=
      targetSpecOf_abilityEffect g1 mrTriggeredObj mrModeGainLifePlayer rfl (by simp [hprop1])
        (staticTargetSpec_ofDomain .anyPlayer) (by simp [mrTriggeredObj, hnoX1])
    have herr := retargetStackObjectAtSlot_illegal_for_chosen_mode_strict_error g1 ⟨0⟩ #[⟨12⟩] ⟨12⟩
      0 #[] false (.objects #[⟨1⟩]) (.permanent ⟨1⟩) mrTriggeredObj eTrg
      rfl (by decide)
      (retargetAnswerToTarget?_objects_single_bf g1 ⟨1⟩ mrCreatureA hbf1A rfl)
      hobj1 hse1 (by decide)
      (by rw [hspec1]; exact not_mem_legalTargetsForSlot_player_permanent g1 _ _ _ _ ⟨1⟩)
    exact withFreshTaskScopeM_error_mr g "Illegal target (CR 601.2c)" _ herr
  · have hidx1 : g.stack.findIdx? (·.objectId == ⟨12⟩) = some 1 := by
      simp [g, mkMrGame, eAct, eTrg, Array.findIdx?, Array.findIdx?.loop, objectId_beq_eq]
    unfold stackEntry?
    rw [setStackEntryTargets_stack g ⟨12⟩ #[.player ⟨1⟩],
      applyCastTargetedEvent_stack_some g ⟨12⟩ #[.player ⟨1⟩] #[] _ 1 hidx1]
    rfl
  · exact ((setStackEntryTargets_preserves_modes g ⟨12⟩ #[.player ⟨1⟩]).stackEntry?_modes ⟨12⟩).symm
  · exact (setStackEntryTargets_preserves_abilityEffect g ⟨12⟩ #[.player ⟨1⟩] #[] ⟨12⟩).trans
      (by rw [hfind12]; rfl)
  · exact (setStackEntryTargets_preserves_triggeredAbility g ⟨12⟩ #[.player ⟨1⟩] #[] ⟨12⟩).trans
      (by rw [hfind12]; rfl)

private def mrCopySpellObj : GameObject :=
  { mrSpellObj with id := ⟨0⟩ }

private def mrCopyBaseEntry : StackEntry :=
  { objectId := ⟨0⟩, controller := ⟨0⟩, targets := #[.player ⟨0⟩], chosenMode := some 1 }

private def mrCopyBaseGame : Game :=
  { mkMrGame #[mrCopySpellObj] #[mrCopyBaseEntry] with
    stateIndex := { objSlots := #[1], objCount := 1, stackIds := #[⟨0⟩] } }

private theorem copy_modal_witness_of_spec
    (g : Game) (copier : PlayerId) (spell : GameObject) (cause : EventCause) (origE : StackEntry)
    (hres :
      let copyId : ObjectId := ⟨g.nextObjectId⟩
      let g' := g.copySingleStackOrCard copier spell 1 true cause
      g'.pending = .resolutionChoice copier (.retargetStackObjects #[copyId] 0 #[] true false) ∧
      ∃ (hsz : g'.stack.size = g.stack.size + 1),
        (g'.stack[g.stack.size]'(by omega)).objectId = copyId ∧
        (g'.stack[g.stack.size]'(by omega)).chosenMode = origE.chosenMode ∧
        (g'.stack[g.stack.size]'(by omega)).extraModes = origE.extraModes ∧
        (∃ copyObj, g'.findObject? copyId = some copyObj ∧
          copyObj.abilityEffect = spell.abilityEffect ∧
          copyObj.triggeredAbility = spell.triggeredAbility))
    (hnext : g.nextObjectId = 100) (hstkSz : g.stack.size = 1)
    (hcm : origE.chosenMode = some 1) (hem : origE.extraModes = #[]) :
    ∃ g',
      g' = g.copySingleStackOrCard copier spell 1 true cause ∧
      g'.pending = .resolutionChoice copier (.retargetStackObjects #[⟨100⟩] 0 #[] true false) ∧
      g'.announceMode copier 0 = .error "Not time to choose a mode (CR 601.2b)" ∧
      ∃ (hsz : g'.stack.size = 2),
        (g'.stack[1]'(by omega)).objectId = ⟨100⟩ ∧
        (g'.stack[1]'(by omega)).chosenMode = some 1 ∧
        (g'.stack[1]'(by omega)).extraModes = #[] := by
  rcases hres with ⟨hpend, hsz, hoid, hcm', hem', _⟩
  rw [hnext] at hpend hoid
  have hsz2 : (g.copySingleStackOrCard copier spell 1 true cause).stack.size = 2 := by
    omega
  have hget : (g.copySingleStackOrCard copier spell 1 true cause).stack[1]'(by omega) =
      (g.copySingleStackOrCard copier spell 1 true cause).stack[g.stack.size]'(by omega) := by
    congr 1; exact hstkSz.symm
  exact ⟨_, rfl, hpend,
    announceMode_retarget_error _ copier copier 0 #[⟨100⟩] 0 #[] true false hpend,
    hsz2, by rw [hget]; exact hoid, by rw [hget]; exact hcm'.trans hcm, by rw [hget]; exact hem'.trans hem⟩

/-- Concrete Witness 5 (CR 115.8 / 707.10 modal spell copying with
`"you may choose new targets for the copy"`):
`copySingleStackOrCard` on `mrCopySpellObj` (`chosenMode = some 1`, targeting
Alice `⟨0⟩`) creates copy `⟨100⟩` carrying the exact same `chosenMode = some 1`
and `extraModes = #[]`, opens `.retargetStackObjects #[⟨100⟩] 0 #[] true false`,
and rejects `announceMode ⟨0⟩ 0` on the resulting state. -/
theorem concrete_copy_modal_spell_may_new_targets_witness :
    ∃ g',
      g' = mrCopyBaseGame.copySingleStackOrCard ⟨0⟩ mrCopySpellObj 1 true (.gameRule .spellCast) ∧
      g'.pending = .resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨100⟩] 0 #[] true false) ∧
      g'.announceMode ⟨0⟩ 0 = .error "Not time to choose a mode (CR 601.2b)" ∧
      ∃ (hsz : g'.stack.size = 2),
        (g'.stack[1]'(by omega)).objectId = ⟨100⟩ ∧
        (g'.stack[1]'(by omega)).chosenMode = some 1 ∧
        (g'.stack[1]'(by omega)).extraModes = #[] := by
  have hcntEq : mrCopyBaseGame.stateIndex.objCount = mrCopyBaseGame.objects.size := rfl
  have hfind0 : mrCopyBaseGame.findObject? ⟨0⟩ = some mrCopySpellObj := rfl
  have hfresh100 : mrCopyBaseGame.findObjectIdx? ⟨100⟩ = none := rfl
  have hfreshStk : mrCopyBaseGame.stack.findIdx? (·.objectId == ⟨mrCopyBaseGame.nextObjectId⟩) = none := by
    simp [mrCopyBaseGame, mkMrGame, mrCopyBaseEntry, Array.findIdx?, Array.findIdx?.loop, objectId_beq_eq]
  have hcmdEmpty : mrCopyBaseGame.zoneObjects .command = #[] := rfl
  have hbfEmpty : mrCopyBaseGame.battlefield = #[] := rfl
  have hstEmpty : mrCopyBaseGame.staticAbilities mrCopySpellObj = #[] :=
    staticAbilities_clean_stack_empty mrCopyBaseGame mrCopySpellObj rfl rfl rfl rfl rfl hbfEmpty hcmdEmpty rfl
  have hcop : mrCopyBaseGame.spellCantBeCopied mrCopySpellObj = false := by
    unfold spellCantBeCopied
    rw [hstEmpty]
    simp [mrCopySpellObj, mrSpellObj]
  exact copy_modal_witness_of_spec mrCopyBaseGame ⟨0⟩ mrCopySpellObj (.gameRule .spellCast) mrCopyBaseEntry
    (copySingleStackOrCard_one_mayNewTargets_preserves_modal_fields mrCopyBaseGame ⟨0⟩ mrCopySpellObj
      (.gameRule .spellCast) mrCopyBaseEntry hcntEq rfl rfl hcop hfind0 rfl rfl hfresh100 hfreshStk)
    rfl rfl rfl rfl

/-- Concrete Witness 6 (CR 115.8 multi-mode `"Choose two"` retargeting across
target slots):
On a `"Choose two"` modal spell (`chosenMode = some 0`, `extraModes = #[1]`,
`targets = #[.permanent ⟨1⟩, .player ⟨0⟩]`), answering `.decline` on Slot 0
through `Game.applyAction` advances `pending` to Slot 1 while preserving both
`chosenMode = some 0` and `extraModes = #[1]` verbatim. -/
theorem concrete_multimode_retarget_advances_slot_preserves_modes_witness :
    let eMulti : StackEntry :=
      { objectId := ⟨10⟩, controller := ⟨0⟩,
        targets := #[.permanent ⟨1⟩, .player ⟨0⟩],
        chosenMode := some 0, extraModes := #[1] }
    let g := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[eMulti]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] false false))
    ∃ gNext,
      g.applyAction ⟨0⟩ .decline = .ok gNext ∧
      gNext.pending = .resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 1 #[.permanent ⟨1⟩, .player ⟨0⟩] false false) ∧
      StackModesPreserved g gNext ∧
      (gNext.stackEntry? ⟨10⟩).map (fun e => (e.chosenMode, e.extraModes)) = some (some 0, #[1]) := by
  let eMulti : StackEntry :=
    { objectId := ⟨10⟩, controller := ⟨0⟩,
      targets := #[.permanent ⟨1⟩, .player ⟨0⟩],
      chosenMode := some 0, extraModes := #[1] }
  let g := mkMrGame #[mrCreatureA, mrCreatureB, mrSpellObj] #[eMulti]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] false false))
  let g0 : Game := { g with taskInsertBase := some g.tasks.size }
  let g1 : Game := g0.change (.pending .none)
  have hbf1 : batchStableFields g1 = { batchStableFields g with pending := .none } :=
    change_pending_batchStableFields g0 .none
  have hstk1 : g1.stack = g.stack := congrArg BatchStableFields.stack hbf1
  have hst1 : g1.stackEntry? ⟨10⟩ = some eMulti := by unfold stackEntry?; rw [hstk1]; rfl
  let gNextCore : Game :=
    g1.change (.pending (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 1 #[.permanent ⟨1⟩, .player ⟨0⟩] false false)))
  let gNext : Game :=
    { gNextCore with taskInsertBase := g.taskInsertBase.map (remapTaskInsertBase g.tasks gNextCore.tasks) }
  have hact : g.applyAction ⟨0⟩ .decline = .ok gNext := by
    rw [applyAction_retarget_reduce g ⟨0⟩ ⟨0⟩ .decline #[⟨10⟩] 0 #[] false false trivial rfl rfl rfl rfl,
      applyActionFor_decline_retarget_eq g ⟨0⟩ ⟨0⟩ #[⟨10⟩] 0 #[] false false rfl,
      answerResolutionChoice_retarget_reduce g ⟨0⟩ #[⟨10⟩] 0 #[] false false .decline rfl]
    apply withFreshTaskScopeM_ok_mr g gNextCore
    change retargetStackObjectAtSlot g1 ⟨0⟩ #[⟨10⟩] 0 #[] false .decline false = .ok gNextCore
    unfold retargetStackObjectAtSlot
    have h0 : (#[⟨10⟩] : Array ObjectId)[0]? = some ⟨10⟩ := rfl
    simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, hst1,
      Option.map_some, Option.getD_some, pure, Except.pure]
    exact congrArg Except.ok (advanceRetarget_nextSlot_eq g1 ⟨0⟩ #[⟨10⟩] 0 2 #[.permanent ⟨1⟩, .player ⟨0⟩] false false (by decide))
  have hbfNext : batchStableFields gNext =
      { batchStableFields g with
        pending := .resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 1 #[.permanent ⟨1⟩, .player ⟨0⟩] false false) } := by
    change batchStableFields gNextCore = _
    rw [change_pending_batchStableFields g1, hbf1]
  have hpres : StackModesPreserved g gNext :=
    StackModesPreserved.of_fields (congrArg BatchStableFields.stack hbfNext).symm
      (congrArg BatchStableFields.objViews hbfNext).symm (congrArg BatchStableFields.objIndex hbfNext).symm
  exact ⟨gNext, hact, congrArg BatchStableFields.pending hbfNext, hpres,
    (hpres.stackEntry?_modes ⟨10⟩).symm⟩

end Game
end Mtg.Engine
