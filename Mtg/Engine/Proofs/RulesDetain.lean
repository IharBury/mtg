import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.ManaAbilities.PlainTap
import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Game.Turns

/-!
# CR 701.35 Detain Formal Proofs (`Mtg.Engine.Proofs.RulesDetain`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.35** (sole subrule
**CR 701.35a**) and its interactions across AST/Layer-3 text changes, combat, activated,
loyalty, and mana abilities, object identity, proposal reversal, interpreter execution,
cleanup persistence, and turn-start / departed-player expiry (zero `sorry`, `axiom`, or `admit`):

- **AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c)**:
  - `detain_applyTextChanges`, `detain_applyTextChanges_empty`
  - `mapPermanentOp_detain`, `foldPermanentOp_detain`
- **Effect Spec, Object Identity, Proposal Remap, & Cleanup Non-Expiry
  (CR 701.35a / 400.7 / 514.2 / 611.2a / 734.1)**:
  - `detainedUntilNextTurnOf_duration`, `detainedUntilNextTurnOf_not_endsAtCleanup`,
    `detainedUntilNextTurnOf_isTimedResolving`, `durationActive_untilNextTurnOf`
  - `effectObject_detained`, `effectObject_cantAttack`, `effectObject_cantActivateAbilitiesOf`
  - `remapProposalGameRule_detained`, `remapProposalGameRule_cantAttack`
- **CR 701.35a Core Enforcement (Attacking, Blocking, Activated/Loyalty/Mana Abilities)**:
  - `isDetained_iff`, `isDetained_empty`, `isDetained_other_object`,
    `isDetained_eq_of_same_id`
  - `isDetained_implies_cantAttackByEffect`, `isDetained_implies_cantBlockUntilEot`,
    `isDetained_implies_cantActivateAbilitiesOfObject` (both `isMana = false` and `isMana = true`)
  - Attacking prohibition (CR 701.35a / 508.1c / 101.2):
    `canAttack_false_of_isDetained`, `canAttack_true_implies_not_detained`
  - Blocking prohibition (CR 701.35a / 509.1b / 101.2):
    `canBlock_false_of_isDetained`, `canBlock_true_implies_not_detained`
  - Activated, loyalty, & mana ability prohibition (CR 701.35a / 602.5 / 605.3 / 606.2 / 116.2b):
    `validateActivationRules_err_of_isDetained`, `validateActivation_err_of_isDetained`,
    `canActivate_false_of_isDetained` (non-turn-face-up special actions),
    `plainTapManaAbilityDefUsable_false_of_isDetained`,
    `manaAbilitiesOf_empty_of_isDetained`, `canTapForPlainMana_false_of_isDetained`
  - Explicit CR 701.35a wording equivalence (`GameRule.cantAttack`, `GameRule.cantBlock`,
    `GameRule.cantActivateAbilitiesOf _ false`):
    `cantAttack_rule_implies_canAttack_false`, `cantBlock_rule_implies_canBlock_false`,
    `cantActivate_rule_implies_cantActivateAbilitiesOfObject`
- **CR 701.35a Execution (`Game.detainPermanent`, `Game.detainPermanents`, `execPermanent`)**:
  - `applyContinuousEffectEvent_created_detained_activeEffects`,
    `applyContinuousEffectEvent_created_detained_objects`
  - `detainPermanent_nonBattlefield_eq` (non-battlefield & phased-out CR 110.1 / 702.26b)
  - `detainPermanent_battlefield_activeEffects`, `detainPermanent_battlefield_forbids_all`,
    `detainPermanent_battlefield_other_not_detained`,
    `detainPermanent_battlefield_other_still_detained`
  - `detainPermanents_empty`, `detainPermanents_nonBattlefield_all`,
    `detainPermanents_battlefield_all_detained`
  - `execPermanent_detain_eq`, `execPermanent_detain_detains_resolved`
- **CR 701.35a / 514.2 / 611.2a / 800.4m / 805.4 / 810.2 Expiry Contracts**:
  - `applyContinuousEffectEvent_expired_clears_singleton_detained`
  - `detain_clearEOT_match_false`, `detain_turnStart_match_iff`, `detain_departed_match_iff`
-/

namespace Mtg.Engine

private theorem objectId_beq_self (x : ObjectId) : (x == x) = true := by
  cases x with | mk raw => exact beq_self_eq_true raw

private theorem objectId_beq_iff (x y : ObjectId) : (x == y) = true ↔ x = y := by
  cases x with | mk rx =>
  cases y with | mk ry =>
  change (rx == ry) = true ↔ ObjectId.mk rx = ObjectId.mk ry
  simp

private theorem playerId_beq_iff (x y : PlayerId) : (x == y) = true ↔ x = y := by
  cases x with | mk rx =>
  cases y with | mk ry =>
  change (rx == ry) = true ↔ PlayerId.mk rx = PlayerId.mk ry
  simp

private theorem effectId_beq_self (x : EffectId) : (x == x) = true := by
  cases x with | mk raw => exact beq_self_eq_true raw

/-! ### 1. AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` Contracts -/

theorem detain_applyTextChanges (tcs : Array TextChange) (objs : ObjectExpr) :
    HasTextChange.applyTextChanges tcs (PermanentOp.detain objs) =
      PermanentOp.detain (HasTextChange.applyTextChanges tcs objs) := by
  change (if tcs.isEmpty then PermanentOp.detain objs
          else PermanentOp.detain (HasTextChange.applyTextChanges tcs objs)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem detain_applyTextChanges_empty (objs : ObjectExpr) :
    HasTextChange.applyTextChanges #[] (PermanentOp.detain objs) =
      PermanentOp.detain objs := rfl

theorem mapPermanentOp_detain (tr : AstTransform) (objs : ObjectExpr) :
    tr.mapPermanentOp (.detain objs) = .detain (tr.expr.mapObjectExpr objs) := rfl

theorem foldPermanentOp_detain {α : Type} (f : AstFold α) (acc : α) (objs : ObjectExpr) :
    f.foldPermanentOp acc (.detain objs) = f.expr.foldObjectExpr acc objs := rfl

namespace Game

/-! ### 2. Effect Spec, Object Identity, Proposal Remap, & Cleanup Persistence -/

theorem detainedUntilNextTurnOf_duration (oid : ObjectId) (p : PlayerId) :
    (ContinuousEffectSpec.detainedUntilNextTurnOf oid p).duration = .untilNextTurnOf p := rfl

/-- CR 701.35a / CR 514.2: Detaining a permanent lasts until the detaining spell or
ability's controller's next turn, NOT until end of turn, so it does not expire at cleanup. -/
theorem detainedUntilNextTurnOf_not_endsAtCleanup (oid : ObjectId) (p : PlayerId) :
    effectEndsAtCleanup (.detainedUntilNextTurnOf oid p) = false := rfl

theorem detainedUntilNextTurnOf_isTimedResolving (p : PlayerId) :
    (EffectDuration.untilNextTurnOf p).isTimedResolvingDuration = true := rfl

theorem durationActive_untilNextTurnOf (g : Game) (p : PlayerId) :
    g.durationActive (.untilNextTurnOf p) = true := rfl

/-- CR 400.7 / CR 701.35a: `.detained` is tied to the permanent's `ObjectId` so leaving
the battlefield expires it immediately and returning creates a new non-detained object. -/
theorem effectObject_detained (oid : ObjectId) (d : EffectDuration) :
    effectObject? (.gameRule (.detained oid) d) = some oid := rfl

theorem effectObject_cantAttack (oid : ObjectId) (d : EffectDuration) :
    effectObject? (.gameRule (.cantAttack oid) d) = some oid := rfl

theorem effectObject_cantActivateAbilitiesOf (oid : ObjectId) (um : Bool) (d : EffectDuration) :
    effectObject? (.gameRule (.cantActivateAbilitiesOf oid um) d) = some oid := rfl

/-- CR 734.1: Proposal-reversal ID remapping preserves `.detained` and `.cantAttack`. -/
theorem remapProposalGameRule_detained (ro : ObjectId → ObjectId) (oid : ObjectId) :
    remapProposalGameRule ro (.detained oid) = .detained (ro oid) := rfl

theorem remapProposalGameRule_cantAttack (ro : ObjectId → ObjectId) (oid : ObjectId) :
    remapProposalGameRule ro (.cantAttack oid) = .cantAttack (ro oid) := rfl

/-! ### 3. CR 701.35a Core Enforcement — Attacking, Blocking, & Activated/Loyalty/Mana Abilities -/

theorem isDetained_iff (g : Game) (o : GameObject) :
    g.isDetained o = true ↔
      ∃ e ∈ g.activeEffects, ∃ d, e.2 = .gameRule (.detained o.id) d ∧ g.durationActive d = true := by
  unfold isDetained
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hmatch⟩
    refine ⟨g.activeEffects[i], Array.getElem_mem hi, ?_⟩
    cases he : g.activeEffects[i] with
    | mk eid spec =>
      rw [he] at hmatch
      dsimp only at hmatch ⊢
      cases spec with
      | gameRule gr d =>
        cases gr with
        | detained oid =>
          simp only [Bool.and_eq_true, objectId_beq_iff] at hmatch
          exact ⟨d, by rw [hmatch.1], hmatch.2⟩
        | _ => simp at hmatch
      | _ => simp at hmatch
  · rintro ⟨⟨eid, spec⟩, hmem, d, hspec, hact⟩
    dsimp only at hspec
    subst hspec
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hget⟩
    refine ⟨i, hi, ?_⟩
    rw [hget]
    simp [objectId_beq_self, hact]

theorem isDetained_empty (g : Game) (o : GameObject) (he : g.activeEffects = #[]) :
    g.isDetained o = false := by
  unfold isDetained
  rw [he]
  simp

/-- CR 701.35a / CR 400.7 / CR 707.2: Detaining permanents with IDs other than `o.id`
(including a copied original or pre-blink object) never makes `o` detained. -/
theorem isDetained_other_object (g : Game) (o : GameObject)
    (hother : ∀ e ∈ g.activeEffects, ∀ oid d, e.2 = .gameRule (.detained oid) d → oid ≠ o.id) :
    g.isDetained o = false := by
  cases h : g.isDetained o with
  | false => rfl
  | true =>
    rcases (isDetained_iff g o).mp h with ⟨e, he, d, hspec, _⟩
    exact absurd rfl (hother e he o.id d hspec)

/-- CR 701.35a: Detain depends strictly on `ObjectId`, not on controller, creature type,
tapped status, face-down/face-up Morph status, DFC face, or Layer-6 abilities. -/
theorem isDetained_eq_of_same_id (g : Game) (o₁ o₂ : GameObject) (hid : o₁.id = o₂.id) :
    g.isDetained o₁ = g.isDetained o₂ := by
  unfold isDetained
  simp [hid]

theorem isDetained_implies_cantAttackByEffect (g : Game) (o : GameObject)
    (hdet : g.isDetained o = true) :
    g.cantAttackByEffect o = true := by
  rcases (isDetained_iff g o).mp hdet with ⟨e, hmem, d, hspec, hact⟩
  unfold cantAttackByEffect
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hget⟩
  refine ⟨i, hi, ?_⟩
  rw [hget]
  cases e with
  | mk eid spec =>
    dsimp only at hspec
    rw [hspec]
    simp [objectId_beq_self, hact]

theorem isDetained_implies_cantBlockUntilEot (g : Game) (o : GameObject)
    (hdet : g.isDetained o = true) :
    g.cantBlockUntilEot o = true := by
  rcases (isDetained_iff g o).mp hdet with ⟨e, hmem, d, hspec, hact⟩
  unfold cantBlockUntilEot
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hget⟩
  refine ⟨i, hi, ?_⟩
  rw [hget]
  cases e with
  | mk eid spec =>
    dsimp only at hspec
    rw [hspec]
    simp [objectId_beq_self, hact]

/-- CR 701.35a / CR 602.5 / CR 605.3 / CR 606.2: A detained permanent's activated abilities
cannot be activated — covering BOTH non-mana activated abilities (`isMana = false`,
including loyalty, Equip, Crew, Saddle, Outlast, Station, Transfigure, Exhaust, Boast,
Power-up) AND mana abilities (`isMana = true`, including basic land intrinsic `{T}` mana
abilities). -/
theorem isDetained_implies_cantActivateAbilitiesOfObject (g : Game) (o : GameObject)
    (isMana : Bool) (hdet : g.isDetained o = true) (activator? : Option PlayerId := none) :
    g.cantActivateAbilitiesOfObject o isMana activator? = true := by
  rcases (isDetained_iff g o).mp hdet with ⟨e, hmem, d, hspec, hact⟩
  unfold cantActivateAbilitiesOfObject
  rw [Bool.or_eq_true]
  left
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hget⟩
  refine ⟨i, hi, ?_⟩
  rw [hget]
  cases e with
  | mk eid spec =>
    dsimp only at hspec
    rw [hspec]
    simp [objectId_beq_self, hact]

/-- CR 701.35a / CR 508.1c / CR 101.2: A detained permanent can't attack (even with Haste,
Vigilance, `"can attack as though it didn't have defender"`, Goad, or `loseAllAbilities`). -/
theorem canAttack_false_of_isDetained (g : Game) (o : GameObject)
    (hdet : g.isDetained o = true) :
    g.canAttack o = false := by
  have hca := isDetained_implies_cantAttackByEffect g o hdet
  unfold canAttack
  simp [hca]

/-- CR 701.35a (necessity): Any permanent permitted to attack by `Game.canAttack` is not detained. -/
theorem canAttack_true_implies_not_detained (g : Game) (o : GameObject)
    (h : g.canAttack o = true) :
    g.isDetained o = false := by
  cases hdet : g.isDetained o with
  | false => rfl
  | true => exact absurd ((canAttack_false_of_isDetained g o hdet) ▸ h) Bool.noConfusion

/-- CR 701.35a / CR 509.1b / CR 101.2: A detained permanent can't block (even with Flying,
Reach, Shadow, Horsemanship, must-block requirements, or `loseAllAbilities`). -/
theorem canBlock_false_of_isDetained (g : Game) (blocker attacker : GameObject)
    (hdet : g.isDetained blocker = true) :
    g.canBlock blocker attacker = false := by
  have hcb := isDetained_implies_cantBlockUntilEot g blocker hdet
  unfold canBlock
  simp [hcb]

/-- CR 701.35a (necessity): Any permanent permitted to block by `Game.canBlock` is not detained. -/
theorem canBlock_true_implies_not_detained (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true) :
    g.isDetained blocker = false := by
  cases hdet : g.isDetained blocker with
  | false => rfl
  | true => exact absurd ((canBlock_false_of_isDetained g blocker attacker hdet) ▸ h) Bool.noConfusion

/-- CR 701.35a / CR 602.5 / CR 605.3 / CR 606.2: For any player `p` (controller or opponent
for `"Any player may activate"` abilities), any activated ability `ab` (regular, loyalty,
keyword, or mana), `Game.validateActivationRules` rejects activation of a detained permanent. -/
theorem validateActivationRules_err_of_isDetained (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (resolvedIdx? : Option Nat) (isMana : Bool)
    (hdet : g.isDetained o = true) :
    (g.validateActivationRules p o ab resolvedIdx? isMana).isOk = false := by
  have hca := isDetained_implies_cantActivateAbilitiesOfObject g o isMana hdet (activator? := some p)
  unfold validateActivationRules
  by_cases hturn : g.cantActivateAbilitiesThisTurn p = true
  · simp [hturn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · simp [hturn, hca, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]

/-- CR 701.35a / CR 602.5 / CR 606.2: `Game.validateActivation` rejects every activated
ability (including loyalty, Equip, Crew, Saddle, Outlast, Boast, Exhaust, Station) on a
detained permanent. -/
theorem validateActivation_err_of_isDetained (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hdet : g.isDetained o = true) :
    (g.validateActivation p o ab idx?).isOk = false := by
  unfold validateActivation
  cases hp : (!g.hasPriority p) with
  | true =>
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
    let resolvedIdx? := idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))
    cases hm : (g.manaAbilityDefs o).any (fun d => d.activatedIdx.isSome && d.activatedIdx == resolvedIdx?) with
    | true =>
      dsimp only [resolvedIdx?] at hm
      simp [Except.isOk, Except.toBool]
    | false =>
      dsimp only [resolvedIdx?] at hm
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hs : (g.splitSecondOnStack && !isManaActivation ab) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hzone : g.validateActivationZone p o ab false with
        | error e => rfl
        | ok u =>
          dsimp only
          have hr := validateActivationRules_err_of_isDetained g p o ab resolvedIdx? false hdet
          cases hres : g.validateActivationRules p o ab resolvedIdx? false with
          | error e => rfl
          | ok _ =>
            simp [hres, Except.isOk, Except.toBool] at hr

/-- CR 701.35a / CR 116.2b: `Game.canActivate` is `false` for every activated ability of a
detained permanent (excluding CR 116.2b face-down Morph/Manifest turn-face-up special actions). -/
theorem canActivate_false_of_isDetained (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hdet : g.isDetained o = true)
    (hNotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false) :
    g.canActivate p o ab idx? = false := by
  have herr := validateActivation_err_of_isDetained g p o ab idx? hdet
  unfold canActivate
  rw [hNotTurnUp]
  simpa using herr

/-- CR 701.35a / CR 605.3: No plain-`{T}` mana ability (including intrinsic basic-land mana
abilities) of a detained permanent is usable. -/
theorem plainTapManaAbilityDefUsable_false_of_isDetained (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef) (hdet : g.isDetained o = true) :
    g.plainTapManaAbilityDefUsable p o d = false := by
  have herr := validateActivationRules_err_of_isDetained g p o d.ability d.activatedIdx true hdet
  unfold plainTapManaAbilityDefUsable
  simp [herr]

/-- CR 701.35a / CR 605.3: A detained permanent produces zero usable plain-`{T}` mana types. -/
theorem manaAbilitiesOf_empty_of_isDetained (g : Game) (o : GameObject)
    (hdet : g.isDetained o = true) :
    g.manaAbilitiesOf o = #[] := by
  unfold manaAbilitiesOf
  rw [← Array.foldl_toList]
  have hstep : ∀ (ds : List ManaAbilityDef),
      ds.foldl (fun acc d =>
        if g.isPlainTapManaAbilityDef ((g.controllerOf o).getD o.owner) o d &&
            g.plainTapManaAbilityDefUsable ((g.controllerOf o).getD o.owner) o d then
          d.output.producibleTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) acc
        else acc) #[] = #[] := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp only [List.foldl_cons,
        plainTapManaAbilityDefUsable_false_of_isDetained g _ o d hdet,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
  exact hstep (g.manaAbilityDefs o).toList

/-- CR 701.35a / CR 605.3: A detained permanent cannot be tapped for plain mana. -/
theorem canTapForPlainMana_false_of_isDetained (g : Game) (p : PlayerId) (o : GameObject)
    (hdet : g.isDetained o = true) :
    g.canTapForPlainMana p o = false := by
  have hempty := manaAbilitiesOf_empty_of_isDetained g o hdet
  unfold canTapForPlainMana
  simp [hempty]

/-! ### 4. Explicit CR 701.35a Wording Equivalence -/

/-- Explicit CR 701.35a wording (`"can't attack"` → `GameRule.cantAttack`) blocks attacking
identically to `GameRule.detained`. -/
theorem cantAttack_rule_implies_canAttack_false (g : Game) (o : GameObject)
    (eid : EffectId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.gameRule (.cantAttack o.id) d) ∈ g.activeEffects)
    (hact : g.durationActive d = true) :
    g.canAttack o = false := by
  have hca : g.cantAttackByEffect o = true := by
    unfold cantAttackByEffect
    rw [Array.any_eq_true]
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hget⟩
    refine ⟨i, hi, ?_⟩
    rw [hget]
    simp [objectId_beq_self, hact]
  unfold canAttack
  simp [hca]

/-- Explicit CR 701.35a wording (`"can't block"` → `GameRule.cantBlock`) blocks blocking
identically to `GameRule.detained`. -/
theorem cantBlock_rule_implies_canBlock_false (g : Game) (blocker attacker : GameObject)
    (eid : EffectId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.gameRule (.cantBlock blocker.id) d) ∈ g.activeEffects)
    (hact : g.durationActive d = true) :
    g.canBlock blocker attacker = false := by
  have hcb : g.cantBlockUntilEot blocker = true := by
    unfold cantBlockUntilEot
    rw [Array.any_eq_true]
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hget⟩
    refine ⟨i, hi, ?_⟩
    rw [hget]
    simp [objectId_beq_self, hact]
  unfold canBlock
  simp [hcb]

/-- Explicit CR 701.35a wording (`"its activated abilities can't be activated"` →
`GameRule.cantActivateAbilitiesOf o.id false`) blocks both non-mana and mana activations
identically to `GameRule.detained`. -/
theorem cantActivate_rule_implies_cantActivateAbilitiesOfObject (g : Game) (o : GameObject)
    (isMana : Bool) (eid : EffectId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.gameRule (.cantActivateAbilitiesOf o.id false) d) ∈ g.activeEffects)
    (hact : g.durationActive d = true) :
    g.cantActivateAbilitiesOfObject o isMana = true := by
  unfold cantActivateAbilitiesOfObject
  rw [Bool.or_eq_true]
  left
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hget⟩
  refine ⟨i, hi, ?_⟩
  rw [hget]
  simp [objectId_beq_self, hact]

/-! ### 5. CR 701.35a Execution (`Game.detainPermanent`, `Game.detainPermanents`, `execPermanent`) -/

/-- CR 701.35a / CR 611.2a: Applying `ContinuousEffectEvent.created` for a detain effect
appends `(eid, .detainedUntilNextTurnOf oid p)` to `activeEffects`. -/
theorem applyContinuousEffectEvent_created_detained_activeEffects (g : Game)
    (eid : EffectId) (oid : ObjectId) (p : PlayerId) :
    (g.applyContinuousEffectEvent (.created eid (.detainedUntilNextTurnOf oid p))).activeEffects =
      g.activeEffects.push (eid, .detainedUntilNextTurnOf oid p) := rfl

/-- CR 701.35a: Creating a detain continuous effect does not mutate `g.objects` (no counters,
no tapping, no combat removal, no designations, no copiable-value changes). -/
theorem applyContinuousEffectEvent_created_detained_objects (g : Game)
    (eid : EffectId) (oid : ObjectId) (p : PlayerId) :
    (g.applyContinuousEffectEvent (.created eid (.detainedUntilNextTurnOf oid p))).objects =
      g.objects := rfl

private theorem setPhasedFields_activeEffects (g : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    (setPhasedFields g oid pIdx? pCtrl?).activeEffects = g.activeEffects := by
  unfold setPhasedFields
  split <;> rfl

private theorem updatePhasedOutTracking_activeEffects (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (updatePhasedOutTracking g g1 c evIdx?).activeEffects = g1.activeEffects := by
  unfold updatePhasedOutTracking
  split
  · split
    · exact setPhasedFields_activeEffects ..
    · rfl
  · split
    · rfl
    · dsimp only
      split
      · split
        · exact setPhasedFields_activeEffects ..
        · rw [setPhasedFields_activeEffects, setPhasedFields_activeEffects]
      · rw [setPhasedFields_activeEffects, setPhasedFields_activeEffects]
  · split
    · rfl
    · rw [setPhasedFields_activeEffects, setPhasedFields_activeEffects]
  · split
    · dsimp only
      split
      · exact setPhasedFields_activeEffects ..
      · rw [setPhasedFields_activeEffects, setPhasedFields_activeEffects]
    · split
      · exact setPhasedFields_activeEffects ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChangesStep_activeEffects (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').activeEffects =
      gOut.activeEffects := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem syncBattlefieldControlChanges_activeEffects (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).activeEffects = g2.activeEffects := by
  unfold syncBattlefieldControlChanges
  dsimp only
  let nm : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  change ((g2.zoneObjects .battlefield).foldl
    (syncBattlefieldControlChangesStep g2 nm preBf evIdx?) g2).activeEffects = g2.activeEffects
  rw [← Array.foldl_toList]
  have hlist : ∀ (os : List GameObject) (acc : Game),
      (os.foldl (syncBattlefieldControlChangesStep g2 nm preBf evIdx?) acc).activeEffects =
        acc.activeEffects := by
    intro os
    induction os with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, syncBattlefieldControlChangesStep_activeEffects]
  exact hlist (g2.zoneObjects .battlefield).toList g2

private theorem applyChange_activeEffects_of_step (g : Game) (c : GameChange) (evIdx? : Option Nat)
    {effs : Array (EffectId × ContinuousEffectSpec)}
    (hstep : (match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?).activeEffects = effs) :
    (g.applyChange c evIdx?).activeEffects = effs := by
  unfold applyChange
  dsimp only
  have hcap : ∀ (st : Game) (cap : Option (ObjectId × Array PlayPermission)),
      (match cap with
       | some (newId, perms) =>
         match h : st.findObjectIdx? newId with
         | some i =>
           have hi : i < st.objects.size := st.findObjectIdx?_lt newId i h
           let o := st.objects[i]
           st.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
         | none => st
       | none => st).activeEffects = st.activeEffects := by
    intro st cap
    cases cap with
    | none => rfl
    | some pair =>
      dsimp only
      split <;> rfl
  let g1 := match c with | .rules r => g.applyRulesEvent r evIdx? | .engine e => g.applyEngineChange e evIdx?
  split
  · rw [updatePhasedOutTracking_activeEffects]
    exact (hcap g1 _).trans hstep
  · rw [syncBattlefieldControlChanges_activeEffects, updatePhasedOutTracking_activeEffects]
    exact (hcap g1 _).trans hstep

private theorem pushInBatch_activeEffects_of_step (batchId : BatchId) (g : Game) (ev : GameEvent)
    (hstep : ∀ (g0 : Game) (evIdx? : Option Nat),
      (match ev.change with
       | .rules r => g0.applyRulesEvent r evIdx?
       | .engine e => g0.applyEngineChange e evIdx?).activeEffects = g0.activeEffects) :
    (pushInBatch batchId g ev).activeEffects = g.activeEffects := by
  unfold pushInBatch
  cases ev with
  | rules t r cause b =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    exact applyChange_activeEffects_of_step _ _ _ (hstep _ _)
  | engine t c b =>
    dsimp only [GameEvent.change]
    exact applyChange_activeEffects_of_step _ _ _ (hstep _ _)

private theorem recordTriggeredWithOrigin_activeEffects (g : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none) :
    (g.recordTriggeredWithOrigin src ctrl ab origin grantorId?).activeEffects = g.activeEffects := by
  unfold recordTriggeredWithOrigin
  exact applyChange_activeEffects_of_step _ _ _ rfl

private theorem closeBatchPlayerDesignations_activeEffects (batchId : BatchId) (g : Game)
    (pl : Player) :
    (closeBatchPlayerDesignations batchId g pl).activeEffects = g.activeEffects := by
  unfold closeBatchPlayerDesignations
  have hgain : ∀ (st : Game) (d : PlayerDesignation),
      (pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id d
        (cause := some (.gameRule .staticAbility)))).activeEffects = st.activeEffects := by
    intro st d
    exact pushInBatch_activeEffects_of_step batchId st _ (fun g0 _ => by
      dsimp only [GameEvent.gainedDesignation, GameEvent.change]
      unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent applyPlayerRingMonarchDesignationEvent
      dsimp only
      split
      · cases d <;> rfl
      · rfl)
  have hlog : ∀ (st : Game) (m : String),
      (pushInBatch batchId st (GameEvent.engine st.turnNumber (.logMsg m))).activeEffects =
        st.activeEffects := by
    intro st m
    exact pushInBatch_activeEffects_of_step batchId st _ (fun _ _ => rfl)
  dsimp only
  have h1 : (if !g.hasEnduringStory pl.id && g.controlsStoried pl.id && g.storiedPermanentCount pl.id ≥ 3 then
      let g1 := pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory
        (cause := some (.gameRule .staticAbility)))
      pushInBatch batchId g1 (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.playerName pl.id} has an enduring story"))
    else g).activeEffects = g.activeEffects := by
    split
    · rw [hlog, hgain]
    · rfl
  have h2 : ∀ (st : Game),
      (if !st.hasCitysBlessing pl.id && st.controlsAscend pl.id && st.permanentCount pl.id ≥ 10 then
        let st1 := pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id .citysBlessing
          (cause := some (.gameRule .staticAbility)))
        pushInBatch batchId st1 (GameEvent.engine st1.turnNumber (.logMsg s!"{st1.playerName pl.id} has the city's blessing"))
      else st).activeEffects = st.activeEffects := by
    intro st
    split
    · rw [hlog, hgain]
    · rfl
  exact (h2 _).trans h1

private theorem closeBatchRingBearer_activeEffects (batchId : BatchId) (g : Game) (pl : Player) :
    (closeBatchRingBearer batchId g pl).activeEffects = g.activeEffects := by
  unfold closeBatchRingBearer
  have hdes : ∀ (st : Game) (snap : EventObject),
      (pushInBatch batchId st (GameEvent.designation st.turnNumber snap .ringBearer false
        (cause := .gameRule .staticAbility))).activeEffects = st.activeEffects := by
    intro st snap
    exact pushInBatch_activeEffects_of_step batchId st _ (fun g0 _ => by
      dsimp only [GameEvent.designation, GameEvent.change]
      unfold applyRulesEvent applyPermanentEvent applyPermanentDesignationEvent
      dsimp only
      split
      · split
        · split
          · unfold modifyPlayer; split <;> rfl
          · rfl
        · split <;> rfl
      · split <;> rfl)
  split
  · rfl
  · split
    · exact hdes ..
    · split
      · rfl
      · exact hdes ..

private theorem closeBatchNonCreatureCombat_activeEffects (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) :
    (closeBatchNonCreatureCombat pre batchId acc o).activeEffects = acc.activeEffects :=
  closeBatchNonCreatureCombat_proj (·.activeEffects) pre batchId acc o (fun st snap =>
    pushInBatch_activeEffects_of_step batchId st _ (fun g0 _ => by
      dsimp only [GameEvent.removedFromCombat, GameEvent.change]
      unfold applyRulesEvent applyCombatEvent
      dsimp only
      split <;> rfl))

private theorem closeBatchConsumeDelayed_activeEffects (batchId : BatchId) (acc : Game)
    (item : PlayerId × DelayedTriggerKind × EventCause) :
    (closeBatchConsumeDelayed batchId acc item).activeEffects = acc.activeEffects := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · exact pushInBatch_activeEffects_of_step batchId acc _ (fun g0 _ => by
      dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.change]
      unfold applyRulesEvent applyDelayedTriggerEvent
      dsimp only
      split <;> rfl)
  · rfl

private theorem closeBatchEnqueueStep_activeEffects (batchId : BatchId)
    (preW : Array WaitingTrigger)
    (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) :
    (closeBatchEnqueueStep batchId preW st wt).1.activeEffects = st.1.activeEffects := by
  unfold closeBatchEnqueueStep
  cases st with | mk acc restSt =>
  cases restSt with | mk q coalesced =>
  dsimp only
  split
  · split
    · rfl
    · exact pushInBatch_activeEffects_of_step batchId acc _ (fun _ _ => rfl)
  · exact recordTriggeredWithOrigin_activeEffects acc _ _ _ batchId wt.grantorId?

private theorem enqueueWaitingTriggers_activeEffects (acc : Game) (q : Array WaitingTrigger) :
    (acc.enqueueWaitingTriggers q).activeEffects = acc.activeEffects := by
  unfold enqueueWaitingTriggers
  dsimp only
  split
  · rfl
  · simp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
    split <;> rfl

private theorem closeBatchWorldSupertypes_activeEffects (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) (g : Game) :
    (closeBatchWorldSupertypes pre batchId batchEvents g).activeEffects = g.activeEffects := by
  have hobj : ∀ (st : Game) (oid : ObjectId) (oc : ObjectChange),
      (pushInBatch batchId st (GameEvent.engine st.turnNumber (.object oid oc))).activeEffects = st.activeEffects := by
    intro st oid oc
    exact pushInBatch_activeEffects_of_step batchId st _ (fun g0 _ => by
      dsimp only [GameEvent.engine, GameEvent.change]
      unfold applyEngineChange applyObjectOrStackChange
      dsimp only
      split <;> rfl)
  have h1 : ∀ (os : List GameObject) (acc : Game),
      (os.foldl (closeBatchWorldSupertype pre batchId) acc).activeEffects = acc.activeEffects := by
    intro os; induction os with
    | nil => intro acc; rfl
    | cons o rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      unfold closeBatchWorldSupertype
      split
      · rfl
      · rfl
      · exact hobj ..
      · exact hobj ..
  have h2 : ∀ (os : List GameObject) (acc : Game),
      (os.foldl (closeBatchWorldSupertypePhasedOut pre batchId) acc).activeEffects = acc.activeEffects := by
    intro os; induction os with
    | nil => intro acc; rfl
    | cons prev rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      unfold closeBatchWorldSupertypePhasedOut
      split
      · rfl
      · split
        · split
          · exact hobj ..
          · rfl
        · rfl
  unfold closeBatchWorldSupertypes
  dsimp only
  split
  · rw [← Array.foldl_toList, h2, ← Array.foldl_toList, h1]
  · rw [← Array.foldl_toList, h1]

private theorem closeBatch_activeEffects (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) :
    (g.closeBatch pre batchId batchEvents).activeEffects = g.activeEffects := by
  unfold closeBatch
  by_cases hemp : batchEvents.isEmpty = true
  · simp only [hemp, ↓reduceIte]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hdes : ∀ (ps : List Player) (acc : Game),
        (ps.foldl (closeBatchPlayerDesignations batchId) acc).activeEffects = acc.activeEffects := by
      intro ps; induction ps with
      | nil => intro acc; rfl
      | cons p rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchPlayerDesignations_activeEffects]
    have hring : ∀ (ps : List Player) (acc : Game),
        (ps.foldl (closeBatchRingBearer batchId) acc).activeEffects = acc.activeEffects := by
      intro ps; induction ps with
      | nil => intro acc; rfl
      | cons p rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchRingBearer_activeEffects]
    have hnc : ∀ (os : List GameObject) (acc : Game),
        (os.foldl (closeBatchNonCreatureCombat pre batchId) acc).activeEffects = acc.activeEffects := by
      intro os; induction os with
      | nil => intro acc; rfl
      | cons o rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchNonCreatureCombat_activeEffects]
    have hdel : ∀ (ds : List (PlayerId × DelayedTriggerKind × EventCause)) (acc : Game),
        (ds.foldl (closeBatchConsumeDelayed batchId) acc).activeEffects = acc.activeEffects := by
      intro ds; induction ds with
      | nil => intro acc; rfl
      | cons d rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchConsumeDelayed_activeEffects]
    have henq : ∀ (wts : List WaitingTrigger) (preW : Array WaitingTrigger)
        (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
        (wts.foldl (closeBatchEnqueueStep batchId preW) st).1.activeEffects = st.1.activeEffects := by
      intro wts preW; induction wts with
      | nil => intro st; rfl
      | cons w rest ih => intro st; simp only [List.foldl_cons]; rw [ih, closeBatchEnqueueStep_activeEffects]
    have htail : ∀ (g3 : Game) (wts : Array WaitingTrigger)
        (fd : Array (PlayerId × DelayedTriggerKind × EventCause)),
        (if wts.isEmpty then g3
         else
           let g4 := fd.foldl (closeBatchConsumeDelayed batchId) g3
           let preWaiting := g4.waitingTriggers
           let res := wts.foldl (closeBatchEnqueueStep batchId preWaiting)
             (g4, #[], (#[] : Array (ObjectId × TriggeredAbility)))
           if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1).activeEffects =
          g3.activeEffects := by
      intro g3 wts fd
      by_cases hw : wts.isEmpty = true
      · simp only [hw, ↓reduceIte]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        have h4 : (fd.foldl (closeBatchConsumeDelayed batchId) g3).activeEffects = g3.activeEffects := by
          rw [← Array.foldl_toList]; exact hdel fd.toList g3
        have hres : ∀ (acc : Game),
            (let res := wts.foldl (closeBatchEnqueueStep batchId acc.waitingTriggers)
                (acc, #[], (#[] : Array (ObjectId × TriggeredAbility)))
             if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1).activeEffects =
              acc.activeEffects := by
          intro acc
          dsimp only
          split
          · rw [← Array.foldl_toList]; exact henq wts.toList acc.waitingTriggers _
          · rw [enqueueWaitingTriggers_activeEffects, ← Array.foldl_toList]
            exact henq wts.toList acc.waitingTriggers _
        rw [hres, h4]
    rw [closeBatchWorldSupertypes_activeEffects, htail]
    rw [← Array.foldl_toList, hnc, ← Array.foldl_toList, hring, ← Array.foldl_toList, hdes]

private theorem flushPendingPfeCheck_activeEffects (g : Game) (keepStillPlayable : Bool) :
    (g.flushPendingPfeCheck keepStillPlayable).activeEffects = g.activeEffects := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · have hstep : ∀ (ids : List ObjectId) (st : Game × Array ObjectId),
        (ids.foldl (flushPfeStep keepStillPlayable) st).1.activeEffects = st.1.activeEffects := by
      intro ids; induction ids with
      | nil => intro st; rfl
      | cons id rest ih =>
        intro st
        simp only [List.foldl_cons]
        rw [ih]
        unfold flushPfeStep
        cases st with | mk acc clearAcc =>
        dsimp only
        split
        · split
          · split
            · unfold recordEngineInline
              exact applyChange_activeEffects_of_step _ _ _ rfl
            · split <;> rfl
          · rfl
        · rfl
    have hrecClear : ∀ (acc : Game) (ids : Array ObjectId),
        (recordEngineInline acc (.clearPfeCheck ids)).activeEffects = acc.activeEffects := by
      intro acc ids
      unfold recordEngineInline
      exact applyChange_activeEffects_of_step _ _ _ (by
        simp only [GameEvent.change, applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
        split <;> rfl)
    dsimp only
    split
    · rw [← Array.foldl_toList]; exact hstep g.pendingPfeCheck.toList _
    · rw [hrecClear, ← Array.foldl_toList]
      exact hstep g.pendingPfeCheck.toList _

private theorem logMsg_activeEffects (g : Game) (msg : String) :
    (g.logMsg msg).activeEffects = g.activeEffects := by
  unfold logMsg Game.change Game.applyEngineEvent
  exact applyChange_activeEffects_of_step _ _ _ rfl

private theorem change_nextEffectId_activeEffects (g : Game) (n : Nat) :
    (g.change (.nextEffectId n)).activeEffects = g.activeEffects := by
  unfold Game.change Game.applyEngineEvent
  exact applyChange_activeEffects_of_step _ _ _ rfl

private theorem applySingleRulesEventInBatch_createdDetained_activeEffects (g : Game)
    (batchId : BatchId) (eid : EffectId) (oid : ObjectId) (p : PlayerId) (c : EventCause) :
    (g.applySingleRulesEventInBatch batchId
      (GameEvent.effectCreated g.turnNumber eid (.detainedUntilNextTurnOf oid p) (cause := c))).1.activeEffects =
      g.activeEffects.push (eid, .detainedUntilNextTurnOf oid p) := by
  unfold applySingleRulesEventInBatch GameEvent.effectCreated
  dsimp only
  split
  · exact applyChange_activeEffects_of_step _ _ _ rfl
  · exact applyChange_activeEffects_of_step _ _ _ rfl

private theorem record_effectCreatedDetained_activeEffects (g : Game) (eid : EffectId)
    (oid : ObjectId) (p : PlayerId) (c : EventCause) :
    (g.record (GameEvent.effectCreated g.turnNumber eid (.detainedUntilNextTurnOf oid p) (cause := c))).activeEffects =
      g.activeEffects.push (eid, .detainedUntilNextTurnOf oid p) := by
  unfold Game.record Game.applyEvent
  dsimp only [GameEvent.effectCreated]
  cases hcb : g.currentBatch with
  | some b =>
    exact applySingleRulesEventInBatch_createdDetained_activeEffects g b.1 eid oid p c
  | none =>
    dsimp only
    split
    · rw [closeBatch_activeEffects]
      exact applySingleRulesEventInBatch_createdDetained_activeEffects
        { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩ eid oid p c
    · rw [flushPendingPfeCheck_activeEffects, closeBatch_activeEffects]
      exact applySingleRulesEventInBatch_createdDetained_activeEffects
        { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩ eid oid p c

/-- CR 701.35a / CR 110.1 / CR 702.26b: Attempting to detain a non-battlefield or phased-out
object does nothing. -/
theorem detainPermanent_nonBattlefield_eq (g : Game) (controller : PlayerId) (o : GameObject)
    (cause : EventCause) (hnot : o.isOnBattlefield = false) :
    g.detainPermanent controller o cause = g := by
  unfold detainPermanent
  simp [hnot]

/-- CR 701.35a: Detaining a phased-in battlefield permanent appends exactly one
`ContinuousEffectSpec.detainedUntilNextTurnOf o.id controller` entry to `activeEffects`. -/
theorem detainPermanent_battlefield_activeEffects (g : Game)
    (controller : PlayerId) (o : GameObject) (cause : EventCause)
    (hbf : o.isOnBattlefield = true) :
    ∃ eid : EffectId,
      (g.detainPermanent controller o cause).activeEffects =
        g.activeEffects.push (eid, .detainedUntilNextTurnOf o.id controller) := by
  unfold detainPermanent
  simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, logMsg_activeEffects]
  unfold createEffect createEffectWith
  dsimp only
  have hrec : ∀ (pair : Game × EventCause),
      pair.1.activeEffects = g.activeEffects →
      ∃ eid : EffectId,
        (pair.1.record (GameEvent.effectCreated pair.1.turnNumber ⟨pair.1.nextEffectId⟩
          (.detainedUntilNextTurnOf o.id controller) (cause := pair.2))).activeEffects =
          g.activeEffects.push (eid, .detainedUntilNextTurnOf o.id controller) := by
    intro pair heq
    refine ⟨⟨pair.1.nextEffectId⟩, ?_⟩
    rw [record_effectCreatedDetained_activeEffects, heq]
  apply hrec
  cases cause with
  | oneShotEffect eid? src ctrl =>
    cases eid? with
    | some cid =>
      dsimp only
      split
      · exact change_nextEffectId_activeEffects g _
      · rfl
    | none =>
      dsimp only
      split
      · exact change_nextEffectId_activeEffects g _
      · rfl
  | _ => rfl

/-- CR 701.35a (end-to-end post-condition): After detaining a live battlefield permanent `o`,
`o` is detained, cannot attack, cannot block any attacker, and cannot have any activated,
loyalty, or mana ability activated. -/
theorem detainPermanent_battlefield_forbids_all (g : Game) (controller : PlayerId)
    (o : GameObject) (cause : EventCause) (hbf : o.isOnBattlefield = true) :
    let g1 := g.detainPermanent controller o cause
    g1.isDetained o = true ∧
      g1.canAttack o = false ∧
      (∀ attacker, g1.canBlock o attacker = false) ∧
      (∀ isMana, g1.cantActivateAbilitiesOfObject o isMana = true) ∧
      (∀ p ab idx isMana, (g1.validateActivationRules p o ab idx isMana).isOk = false) ∧
      (∀ p ab idx, (g1.validateActivation p o ab idx).isOk = false) ∧
      (∀ p, g1.canTapForPlainMana p o = false) := by
  obtain ⟨eid, hact⟩ :=
    detainPermanent_battlefield_activeEffects g controller o cause hbf
  have hdet : (g.detainPermanent controller o cause).isDetained o = true := by
    rw [isDetained_iff]
    refine ⟨(eid, .detainedUntilNextTurnOf o.id controller), ?_, .untilNextTurnOf controller, rfl, rfl⟩
    rw [hact]
    exact Array.mem_push_self
  exact ⟨hdet,
    canAttack_false_of_isDetained _ o hdet,
    fun atk => canBlock_false_of_isDetained _ o atk hdet,
    fun isMana => isDetained_implies_cantActivateAbilitiesOfObject _ o isMana hdet,
    fun p ab idx isMana => validateActivationRules_err_of_isDetained _ p o ab idx isMana hdet,
    fun p ab idx => validateActivation_err_of_isDetained _ p o ab idx hdet,
    fun p => canTapForPlainMana_false_of_isDetained _ p o hdet⟩

/-- CR 701.35a (peer isolation — non-detained peer): Detaining permanent `o` never makes any
distinct non-detained permanent `other` (`o.id ≠ other.id`) detained. -/
theorem detainPermanent_battlefield_other_not_detained (g : Game) (controller : PlayerId)
    (o other : GameObject) (cause : EventCause) (hbf : o.isOnBattlefield = true)
    (hne : o.id ≠ other.id)
    (hnone : ∀ e ∈ g.activeEffects, ∀ d, e.2 ≠ .gameRule (.detained other.id) d) :
    (g.detainPermanent controller o cause).isDetained other = false := by
  obtain ⟨eid, hact⟩ :=
    detainPermanent_battlefield_activeEffects g controller o cause hbf
  apply isDetained_other_object
  intro e he oid d hspec hEq
  rw [hEq] at hspec
  rw [hact] at he
  rcases Array.mem_push.mp he with hmem | rfl
  · exact hnone e hmem d hspec
  · dsimp only [ContinuousEffectSpec.detainedUntilNextTurnOf] at hspec
    injection hspec with hgr _
    injection hgr with hoid
    exact hne hoid

/-- CR 701.35a (peer preservation — already detained peer): Detaining permanent `o` preserves
any existing `.detainedUntilNextTurnOf` entry on another permanent `other`. -/
theorem detainPermanent_battlefield_other_still_detained (g : Game) (controller : PlayerId)
    (o other : GameObject) (cause : EventCause) (eid0 : EffectId) (q : PlayerId)
    (hmem : (eid0, .detainedUntilNextTurnOf other.id q) ∈ g.activeEffects) :
    (eid0, .detainedUntilNextTurnOf other.id q) ∈ (g.detainPermanent controller o cause).activeEffects ∧
      (g.detainPermanent controller o cause).isDetained other = true := by
  have hmem' : (eid0, .detainedUntilNextTurnOf other.id q) ∈ (g.detainPermanent controller o cause).activeEffects := by
    cases hbf : o.isOnBattlefield with
    | false =>
      rw [detainPermanent_nonBattlefield_eq g controller o cause hbf]
      exact hmem
    | true =>
      obtain ⟨eid, hact⟩ := detainPermanent_battlefield_activeEffects g controller o cause hbf
      rw [hact]
      exact Array.mem_push.mpr (.inl hmem)
  refine ⟨hmem', ?_⟩
  rw [isDetained_iff]
  exact ⟨(eid0, .detainedUntilNextTurnOf other.id q), hmem', .untilNextTurnOf q, rfl, rfl⟩

theorem detainPermanents_empty (g : Game) (controller : PlayerId) (cause : EventCause) :
    g.detainPermanents controller #[] cause = g := rfl

theorem detainPermanents_nonBattlefield_all (g : Game) (controller : PlayerId)
    (objs : Array GameObject) (cause : EventCause)
    (hnone : ∀ o ∈ objs, o.isOnBattlefield = false) :
    g.detainPermanents controller objs cause = g := by
  unfold detainPermanents
  rw [← Array.foldl_toList]
  have hlist : ∀ (xs : List GameObject) (acc : Game),
      (∀ o ∈ xs, o.isOnBattlefield = false) →
      xs.foldl (fun st o => st.detainPermanent controller o cause) acc = acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons x rest ih =>
      intro acc hall
      simp only [List.foldl_cons,
        detainPermanent_nonBattlefield_eq acc controller x cause (hall x List.mem_cons_self)]
      exact ih acc (fun y hy => hall y (List.mem_cons_of_mem x hy))
  exact hlist objs.toList g (fun o ho => hnone o (Array.mem_def.mpr ho))

/-- CR 701.35a (batch / mass detain): Detaining an array of permanents (e.g., *Azorius
Justiciar*, *Archon of the Triumvirate*, *Lyev Decree*, *Lavinia of the Tenth*) detains
every phased-in battlefield permanent in `objs`. -/
theorem detainPermanents_battlefield_all_detained (g : Game) (controller : PlayerId)
    (objs : Array GameObject) (cause : EventCause) (o : GameObject)
    (hmem : o ∈ objs) (hbf : o.isOnBattlefield = true) :
    (g.detainPermanents controller objs cause).isDetained o = true := by
  unfold detainPermanents
  rw [← Array.foldl_toList]
  have hpres : ∀ (xs : List GameObject) (acc : Game) (eid0 : EffectId),
      (eid0, .detainedUntilNextTurnOf o.id controller) ∈ acc.activeEffects →
      (eid0, .detainedUntilNextTurnOf o.id controller) ∈
        (xs.foldl (fun st x => st.detainPermanent controller x cause) acc).activeEffects := by
    intro xs
    induction xs with
    | nil => intro acc eid0 h; exact h
    | cons x rest ih =>
      intro acc eid0 h
      simp only [List.foldl_cons]
      exact ih _ eid0 (detainPermanent_battlefield_other_still_detained acc controller x o cause eid0 controller h).1
  have hlist : ∀ (xs : List GameObject) (acc : Game),
      o ∈ xs →
      ∃ eid0 : EffectId,
        (eid0, .detainedUntilNextTurnOf o.id controller) ∈
          (xs.foldl (fun st x => st.detainPermanent controller x cause) acc).activeEffects := by
    intro xs
    induction xs with
    | nil => intro acc h; cases h
    | cons x rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · obtain ⟨eid, hact⟩ := detainPermanent_battlefield_activeEffects acc controller o cause hbf
        refine ⟨eid, hpres rest _ eid ?_⟩
        rw [hact]
        exact Array.mem_push_self
      · exact ih _ hrest
  obtain ⟨eid0, hmem0⟩ := hlist objs.toList g (Array.mem_def.mp hmem)
  rw [isDetained_iff]
  exact ⟨(eid0, .detainedUntilNextTurnOf o.id controller), hmem0, .untilNextTurnOf controller, rfl, rfl⟩

/-- CR 701.35a (interpreter execution): `execPermanent g ctx (.detain objs)` resolves live
battlefield objects via `resolveLiveObjects` and passes them directly to `Game.detainPermanents`
under `ctx.controller`, yielding no `StepOutcome` or follow-up continuations. -/
theorem execPermanent_detain_eq (g : Game) (ctx : InterpCtx) (objs : ObjectExpr) :
    execPermanent g ctx (.detain objs) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      (g.detainPermanents ctx.controller live cause, none, #[]) := rfl

/-- CR 701.35a (interpreter post-condition): Every phased-in battlefield permanent resolved
by `objs` is detained after executing `Instruction.permanent (.detain objs)`. -/
theorem execPermanent_detain_detains_resolved (g : Game) (ctx : InterpCtx) (objs : ObjectExpr)
    (o : GameObject)
    (hmem : o ∈ resolveLiveObjects g (interpEnv g ctx) objs)
    (hbf : o.isOnBattlefield = true) :
    (execPermanent g ctx (.detain objs)).1.isDetained o = true := by
  rw [execPermanent_detain_eq]
  dsimp only
  apply detainPermanents_battlefield_all_detained
  · exact Array.mem_filter.mpr ⟨hmem, hbf⟩
  · exact hbf

/-! ### 6. CR 701.35a / 514.2 / 611.2a / 800.4m / 805.4 / 810.2 Expiry Contracts -/

/-- CR 701.35a / CR 611.2a: Expiring the sole `.detained` effect via `applyContinuousEffectEvent`
removes it from `activeEffects` and immediately clears `Game.isDetained`. -/
theorem applyContinuousEffectEvent_expired_clears_singleton_detained (g : Game)
    (eid : EffectId) (oid : ObjectId) (p : PlayerId) (o : GameObject)
    (hact : g.activeEffects = #[(eid, .detainedUntilNextTurnOf oid p)]) :
    (g.applyContinuousEffectEvent (.expired eid (some (.detainedUntilNextTurnOf oid p)))).isDetained o =
      false := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [hact, effectId_beq_self]
  have heff : (g.applyContinuousEffectEvent (.expired eid (some (.detainedUntilNextTurnOf oid p)))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [hact]
  exact isDetained_empty _ o heff

/-- CR 701.35a / CR 514.2: The cleanup expiry predicate in `Turns.clearEOT` is `false` for
`ContinuousEffectSpec.detainedUntilNextTurnOf oid q`, so detaining persists across end of turn. -/
theorem detain_clearEOT_match_false (g : Game) (eid : EffectId) (oid : ObjectId) (q : PlayerId) :
    let d := (ContinuousEffectSpec.detainedUntilNextTurnOf oid q).duration
    (d.endsAtCleanup ||
      match d with
      | .untilEndOfNextTurnOf r =>
        (r == g.activePlayer || g.areTeammates r g.activePlayer) &&
          g.isSharedTurnFinalSeat && g.hasTurnBegunSince eid r
      | _ => false) = false := rfl

/-- CR 701.35a / CR 611.2a / CR 805.4 / CR 810.2: The turn-start expiry predicate in
`Turns.beginTurnStartExpiryPrefix` and `Turns.expireUntilTurnCommandEffects` matches
`ContinuousEffectSpec.detainedUntilNextTurnOf oid q` if and only if `q = p` (or `q` is a
teammate of `p` on a Two-Headed Giant shared turn when `includeTeammates = true`). -/
theorem detain_turnStart_match_iff (g : Game) (p q : PlayerId) (includeTeammates : Bool)
    (oid : ObjectId) :
    (match (ContinuousEffectSpec.detainedUntilNextTurnOf oid q).duration with
     | .untilNextTurnOf r => r == p || (includeTeammates && g.areTeammates r p)
     | _ => false) = true ↔
      (q = p ∨ (includeTeammates = true ∧ g.areTeammates q p = true)) := by
  simp [ContinuousEffectSpec.detainedUntilNextTurnOf, ContinuousEffectSpec.duration,
    Bool.or_eq_true, Bool.and_eq_true, playerId_beq_iff]

/-- CR 701.35a / CR 800.4m: The departed-player expiry predicate in
`Turns.expireUntilNextTurnEffects` matches `ContinuousEffectSpec.detainedUntilNextTurnOf oid q`
when `q` (and `q`'s entire team) has left the game and `q`'s skipped turn slot is reached. -/
theorem detain_departed_match_iff (g : Game) (p q : PlayerId) (oid : ObjectId)
    (hNoTeam : g.players.any (fun m => g.stillInGame m.id && g.areTeammates p m.id) = false) :
    let teamHasLiving := g.players.any (fun m => g.stillInGame m.id && g.areTeammates p m.id)
    (match (ContinuousEffectSpec.detainedUntilNextTurnOf oid q).duration with
     | .untilNextTurnOf r | .untilNextStepOf r _ | .untilEndOfNextTurnOf r =>
       r == p || (!teamHasLiving && g.areTeammates r p)
     | _ => false) = true ↔
      (q = p ∨ g.areTeammates q p = true) := by
  simp [ContinuousEffectSpec.detainedUntilNextTurnOf, ContinuousEffectSpec.duration, hNoTeam,
    Bool.or_eq_true, playerId_beq_iff]

end Game
end Mtg.Engine
