import Mtg.Engine.Deck
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.ReducersReplay
import Mtg.Engine.Proofs.RulesDeathtouch

/-!
# CR 701.69 Heal Formal Proofs (`Mtg.Engine.Proofs.RulesHeal`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.69** (sole subrule
**CR 701.69a**: *"To heal damage already dealt to a permanent, remove that marked damage
from that permanent. If an effect states that damage already dealt to a permanent 'is healed,'
that permanent's controller removes all marked damage from that permanent."*) and its
interactions with **CR 107.1b** (negative values clamped to `0`), **CR 110.1** (permanents
on the battlefield), **CR 114.4** (emblems in the command zone), **CR 120.3c–e,h** (marked
damage vs. `-1 / -1`, loyalty, and defense counters), **CR 120.6** (marked damage on
noncreature permanents), **CR 120.8** (zero/prevented damage), **CR 510.2** (simultaneous
damage batches), **CR 605.1a–b** (mana ability compatibility), **CR 612.2 / 613.1c**
(Layer-3 text-change functoriality), **CR 614.1a** (`healOtherDamageWhenDealt`),
**CR 702.26b** (phased-out permanents), **CR 704.5g–h** (lethal damage vs. deathtouch SBAs),
**CR 903.4** (Commander color identity), and `StateIndex.Valid` preservation:

1. **AST, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, CR 605.1a–b & CR 903.4 Contracts**:
   - `PermanentOp.healDamage_applyTextChanges_empty`
   - `StaticReplacementSpec.healOtherDamageWhenDealt_applyTextChanges_empty`
   - `AstTransform.mapPermanentOp_healDamage`
   - `AstFold.foldPermanentOp_healDamage_none`, `AstFold.foldPermanentOp_healDamage_some`
   - `Instruction.couldAddMana_healDamage_false`,
     `Instruction.movesToOrFromLibrary_healDamage_false`,
     `Instruction.doesNothing_healDamage_false`
   - `Deck.instructionManaColors_healDamage_empty`
2. **Event Reducers (`applyDamageEvent` & `applyChange`) — CR 701.69a Core Damage Removal Laws**:
   - `Game.applyDamageEvent_markedCleared_singleton`,
     `Game.applyDamageEvent_markedCleared_singleton_other`,
     `Game.applyDamageEvent_markedCleared_singleton_preserves_counters`,
     `Game.applyDamageEvent_markedCleared_mem`,
     `Game.applyDamageEvent_markedCleared_not_mem`,
     `Game.applyDamageEvent_markedCleared_preserves_indexValid`
   - `Game.applyDamageEvent_markedRemoved_exact`,
     `Game.applyDamageEvent_markedRemoved_reduces_exact`,
     `Game.applyDamageEvent_markedRemoved_clamp_zero`,
     `Game.applyDamageEvent_markedRemoved_nonneg`,
     `Game.applyDamageEvent_markedRemoved_zero_nonneg`,
     `Game.applyDamageEvent_markedRemoved_other`,
     `Game.applyDamageEvent_markedRemoved_preserves_counters`,
     `Game.applyDamageEvent_markedRemoved_missing_noop`,
     `Game.applyDamageEvent_markedRemoved_preserves_indexValid`
   - `Game.applyChange_damageMarkedCleared_singleton`,
     `Game.applyChange_damageMarkedRemoved_exact`
3. **CR 701.69a Passive Controller Attribution (`EventCause.withOneShotController` & `Game.healDamageCause`)**:
   - `EventCause.withOneShotController_oneShotEffect`,
     `EventCause.withOneShotController_replaced`,
     `EventCause.withOneShotController_turnBased`
   - `Game.healDamageCause_active`,
     `Game.healDamageCause_passive_controlled`,
     `Game.healDamageCause_passive_uncontrolled`
4. **One-Shot Runtime Helpers (`healPermanentDamage`, `healPermanentsDamage`, `execPermanent`)**:
   - `Game.healPermanentDamage_notOnBattlefield`,
     `Game.healPermanentDamage_missing`,
     `Game.healPermanentDamage_zeroDamage`,
     `Game.healPermanentDamage_amountZero`,
     `Game.healPermanentDamage_all_damaged`,
     `Game.healPermanentDamage_partial_damaged`,
     `Game.healPermanentDamage_all_clears_damage_inBatch`,
     `Game.healPermanentDamage_partial_reduces_damage_inBatch`
   - `Game.healPermanentsDamage_empty`,
     `Game.healPermanentsDamage_singleton_damaged`,
     `Game.healPermanentsDamage_singleton_noop`,
     `Game.healPermanentsDamage_amountZero`,
     `Game.healPermanentsDamage_all_nonBattlefield_noop`,
     `Game.healPermanentsDamage_ids_subset`,
     `Game.healPermanentsDamage_tot_eq_zero_iff_ids_empty`
   - `Game.execPermanent_healDamage_zero_val`,
     `Game.execPermanent_healDamage_empty_live`
5. **Static Replacement `healOtherDamageWhenDealt` & Simultaneous-Batch Safety**:
   - `Game.dealtDamageToInCurrentBatch_none`,
     `Game.dealtDamageToInCurrentBatch_after_dealt_in_batch`
   - `Game.hasHealOtherDamageWhenDealt_empty_board`,
     `Game.hasHealOtherDamageWhenDealt_of_matching`
   - `Game.applyMarkedDamage_zero_noop_heal`,
     `Game.applyMarkedDamage_healOther_sequential`,
     `Game.applyMarkedDamage_healOther_simultaneous_no_clear`,
     `Game.applyMarkedDamage_healOther_undamaged_no_clear`
6. **SBA Interactions (CR 704.5g Lethal Damage vs. CR 704.5h Deathtouch)**:
   - `Game.deathtouchDealtSinceLastSba_preserves_after_markedCleared`,
     `Game.deathtouchDealtSinceLastSba_preserves_after_markedRemoved`
   - `Game.heal_avoids_lethalDamage_704_5g`,
     `Game.partial_heal_avoids_lethalDamage_704_5g`
7. **Concrete Non-Vacuity Witnesses**.
-/

namespace Mtg.Engine

/-! ### 1. AST, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, CR 605.1a–b & CR 903.4 Contracts -/

private theorem shortCircuitExprFold_preserves_eq_hl :
    ({ shortCircuit := id } : ExprFold Bool).Preserves Eq :=
  { refl := fun _ => rfl
    trans := fun _ _ _ h1 h2 => h1.trans h2
    onVar := fun _ _ => rfl
    onObjectRef := fun _ _ => rfl
    onPlayerExpr := fun _ _ => rfl
    onObjectPred := fun _ _ => rfl
    onObjectExpr := fun _ _ => rfl
    onValueExpr := fun _ _ => rfl
    onManaSpentPred := fun _ _ => rfl
    onEventHistoryPred := fun _ _ => rfl
    onCondition := fun _ _ => rfl }

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `PermanentOp.healDamage` identical. -/
theorem PermanentOp.healDamage_applyTextChanges_empty
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    HasTextChange.applyTextChanges #[] (PermanentOp.healDamage objs amount? passive) =
      PermanentOp.healDamage objs amount? passive := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `healOtherDamageWhenDealt` identical. -/
theorem StaticReplacementSpec.healOtherDamageWhenDealt_applyTextChanges_empty
    (subj : StaticSubject) :
    HasTextChange.applyTextChanges #[] (StaticReplacementSpec.healOtherDamageWhenDealt subj) =
      StaticReplacementSpec.healOtherDamageWhenDealt subj := rfl

/-- `AstTransform.mapPermanentOp` transforms `objs` and `amount?` on `.healDamage` while
preserving `passive`. -/
theorem AstTransform.mapPermanentOp_healDamage (tr : AstTransform)
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    tr.mapPermanentOp (.healDamage objs amount? passive) =
      .healDamage (tr.expr.mapObjectExpr objs) (amount?.map tr.expr.mapValueExpr) passive := rfl

/-- `AstFold.foldPermanentOp` on `.healDamage objs none passive` folds solely `objs`. -/
theorem AstFold.foldPermanentOp_healDamage_none {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (passive : Bool) :
    f.foldPermanentOp acc (.healDamage objs none passive) =
      f.expr.foldObjectExpr acc objs := by
  simp [AstFold.foldPermanentOp, AstFold.foldOption, ExprFold.foldOption]

/-- `AstFold.foldPermanentOp` on `.healDamage objs (some v) passive` folds `objs` then `v`
(honoring short-circuiting). -/
theorem AstFold.foldPermanentOp_healDamage_some {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (v : ValueExpr) (passive : Bool) :
    f.foldPermanentOp acc (.healDamage objs (some v) passive) =
      let acc1 := f.expr.foldObjectExpr acc objs
      if f.expr.shortCircuit acc1 then acc1 else f.expr.foldValueExpr acc1 v := by
  simp [AstFold.foldPermanentOp, AstFold.foldOption, ExprFold.foldOption]

/-- CR 605.1a–b: A one-shot Heal instruction cannot add mana. -/
theorem Instruction.couldAddMana_healDamage_false
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    Instruction.couldAddMana (.permanent (.healDamage objs amount? passive)) = false := by
  have ho : ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = false :=
    (ExprFold.foldObjectExpr_rel shortCircuitExprFold_preserves_eq_hl false objs).symm
  unfold Instruction.couldAddMana
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.couldAddManaFold, AstFold.foldPermanentOp, AstFold.foldOption,
    ExprFold.foldOption]
  cases amount? with
  | none => exact ho
  | some v =>
    have hv : ({ shortCircuit := id } : ExprFold Bool).foldValueExpr false v = false :=
      (ExprFold.foldValueExpr_rel shortCircuitExprFold_preserves_eq_hl false v).symm
    change (if ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = true
            then ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs
            else ({ shortCircuit := id } : ExprFold Bool).foldValueExpr
              (({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs) v) = false
    rw [ho]
    exact hv

/-- CR 605.1a: A one-shot Heal instruction never moves cards to or from a library. -/
theorem Instruction.movesToOrFromLibrary_healDamage_false
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    Instruction.movesToOrFromLibrary (.permanent (.healDamage objs amount? passive)) = false := by
  have ho : ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = false :=
    (ExprFold.foldObjectExpr_rel shortCircuitExprFold_preserves_eq_hl false objs).symm
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPermanentOp, AstFold.foldOption,
    ExprFold.foldOption]
  cases amount? with
  | none => exact ho
  | some v =>
    have hv : ({ shortCircuit := id } : ExprFold Bool).foldValueExpr false v = false :=
      (ExprFold.foldValueExpr_rel shortCircuitExprFold_preserves_eq_hl false v).symm
    change (if ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = true
            then ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs
            else ({ shortCircuit := id } : ExprFold Bool).foldValueExpr
              (({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs) v) = false
    rw [ho]
    exact hv

/-- `PermanentOp.healDamage` is a substantive rules action (`doesNothing = false`). -/
theorem Instruction.doesNothing_healDamage_false
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    Instruction.doesNothing (.permanent (.healDamage objs amount? passive)) = false := by
  simp [Instruction.doesNothing]

/-- CR 903.4: A one-shot Heal instruction carries no mana symbols and contributes no colors
to Commander color identity. -/
theorem Deck.instructionManaColors_healDamage_empty
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    instructionManaColors.foldInstruction ColorSet.empty
      (.permanent (.healDamage objs amount? passive)) = ColorSet.empty := by
  have hexpr : ({} : ExprFold ColorSet).Preserves Eq :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      onVar := fun _ _ => rfl
      onObjectRef := fun _ _ => rfl
      onPlayerExpr := fun _ _ => rfl
      onObjectPred := fun _ _ => rfl
      onObjectExpr := fun _ _ => rfl
      onValueExpr := fun _ _ => rfl
      onManaSpentPred := fun _ _ => rfl
      onEventHistoryPred := fun _ _ => rfl
      onCondition := fun _ _ => rfl }
  have ho : ({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs = ColorSet.empty :=
    (ExprFold.foldObjectExpr_rel hexpr ColorSet.empty objs).symm
  simp only [instructionManaColors, AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    AstFold.foldPermanentOp, AstFold.foldOption, ExprFold.foldOption]
  cases amount? with
  | none => exact ho
  | some v =>
    have hv : ({} : ExprFold ColorSet).foldValueExpr ColorSet.empty v = ColorSet.empty :=
      (ExprFold.foldValueExpr_rel hexpr ColorSet.empty v).symm
    change (if ({} : ExprFold ColorSet).shortCircuit
                (({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs) = true
            then ({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs
            else ({} : ExprFold ColorSet).foldValueExpr
              (({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs) v) = ColorSet.empty
    rw [ho]
    exact hv

/-! ### 2. Event Reducers (`applyDamageEvent` & `applyChange`) — CR 701.69a Core Damage Removal Laws -/

private theorem setObjectAt_findObjectIdx?_hl (g : Game) (i : Nat) (o' : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o'.id) (hzone : g.objects[i].zone = o'.zone)
    (q : ObjectId) :
    (g.setObjectAt i o' hi hid hzone).findObjectIdx? q = g.findObjectIdx? q := by
  have hmap : (g.objects.set i o' hi).map (·.id) = g.objects.map (·.id) := by
    apply Array.ext
    · simp
    · intro k hk1 hk2
      simp only [Array.getElem_map]
      by_cases h : k = i
      · subst h; rw [Array.getElem_set_self]; exact hid.symm
      · rw [Array.getElem_set_ne (h := Ne.symm h)]
  have hfindEq : (g.objects.set i o' hi).findIdx? (fun x => x.id == q) =
      g.objects.findIdx? (fun x => x.id == q) := by
    have hpred : ∀ (arr : Array GameObject),
        arr.findIdx? (fun x => x.id == q) = (arr.map (·.id)).findIdx? (fun x => x == q) := by
      intro arr
      simp only [Array.findIdx?_map]
      rfl
    rw [hpred, hpred, hmap]
  unfold Game.findObjectIdx? Game.setObjectAt
  dsimp only
  simp only [Array.size_set, hfindEq]
  by_cases hcnt : (g.stateIndex.objCount == g.objects.size) = true
  · simp only [hcnt, ↓reduceIte]
    cases hslot : g.stateIndex.findObjIdx? q with
    | none => rfl
    | some idx =>
      by_cases hlt : idx < g.objects.size
      · have hidEq : ((g.objects.set i o' hi)[idx]'(by simp [hlt])).id = g.objects[idx].id := by
          by_cases h : idx = i
          · subst h; rw [Array.getElem_set_self]; exact hid.symm
          · rw [Array.getElem_set_ne (h := Ne.symm h)]
        simp only [hlt, ↓reduceDIte, hidEq]
      · simp only [hlt, ↓reduceDIte]
  · simp only [hcnt, Bool.false_eq_true, ↓reduceIte]

private theorem findObject?_setObjectAt_self_hl (g : Game) (i : Nat) (o' : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o'.id) (hzone : g.objects[i].zone = o'.zone)
    (hidx : g.findObjectIdx? o'.id = some i) :
    (g.setObjectAt i o' hi hid hzone).findObject? o'.id = some o' := by
  have h1 : (g.setObjectAt i o' hi hid hzone).findObjectIdx? o'.id = some i := by
    rw [setObjectAt_findObjectIdx?_hl]; exact hidx
  unfold Game.findObject?
  rw [h1]
  exact Array.getElem?_set_self (by omega)

private theorem findObject?_setObjectAt_other_hl (g : Game) (i : Nat) (o' : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o'.id) (hzone : g.objects[i].zone = o'.zone)
    (otherId : ObjectId) (hne : otherId ≠ g.objects[i].id) :
    (g.setObjectAt i o' hi hid hzone).findObject? otherId = g.findObject? otherId := by
  unfold Game.findObject?
  rw [setObjectAt_findObjectIdx?_hl]
  cases h : g.findObjectIdx? otherId with
  | none => rfl
  | some j =>
    have hj : j < g.objects.size := g.findObjectIdx?_lt otherId j h
    have hneq : i ≠ j := by
      intro hjeq
      subst hjeq
      have hobjId : g.objects[i].id = otherId := g.findObjectIdx?_get_id otherId i h
      exact hne hobjId.symm
    exact Array.getElem?_set_ne hi hneq

private def clearOneDamage (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl
  | none => acc

private theorem clearOneDamage_findObjectIdx? (acc : Game) (id q : ObjectId) :
    (clearOneDamage acc id).findObjectIdx? q = acc.findObjectIdx? q := by
  unfold clearOneDamage
  split
  · exact setObjectAt_findObjectIdx?_hl ..
  · rfl

private theorem clearOneDamage_findObject?_self (acc : Game) (id : ObjectId) (i : Nat)
    (hidx : acc.findObjectIdx? id = some i) :
    let hi : i < acc.objects.size := acc.findObjectIdx?_lt id i hidx
    let o := acc.objects[i]
    (clearOneDamage acc id).findObject? id = some { o with status := { o.status with damage := 0 } } := by
  intro hi o
  have hid : o.id = id := acc.findObjectIdx?_get_id id i hidx
  have hstep : clearOneDamage acc id =
      acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl := by
    unfold clearOneDamage
    split
    · rename_i j hj
      have : j = i := by rw [hidx] at hj; cases hj; rfl
      subst this; rfl
    · rename_i hnone
      rw [hidx] at hnone; cases hnone
  rw [hstep]
  have hidx' : acc.findObjectIdx? o.id = some i := by rw [hid]; exact hidx
  simpa [hid] using findObject?_setObjectAt_self_hl acc i
    { o with status := { o.status with damage := 0 } } hi rfl rfl hidx'

private theorem clearOneDamage_damage_self (acc : Game) (id : ObjectId) (i : Nat)
    (hidx : acc.findObjectIdx? id = some i) :
    ((clearOneDamage acc id).findObject? id).map (·.status.damage) = some 0 := by
  rw [clearOneDamage_findObject?_self acc id i hidx]
  rfl

private theorem clearOneDamage_findObject?_other (acc : Game) (id q : ObjectId)
    (hne : q ≠ id) :
    (clearOneDamage acc id).findObject? q = acc.findObject? q := by
  unfold clearOneDamage
  split
  · rename_i i hidx
    have hid : (acc.objects[i]'(acc.findObjectIdx?_lt id i hidx)).id = id :=
      acc.findObjectIdx?_get_id id i hidx
    apply findObject?_setObjectAt_other_hl
    rw [hid]
    exact hne
  · rfl

private theorem clearOneDamage_preserves_zero_damage (acc : Game) (id q : ObjectId)
    (hzero : (acc.findObject? q).map (·.status.damage) = some 0) :
    ((clearOneDamage acc id).findObject? q).map (·.status.damage) = some 0 := by
  by_cases hq : q = id
  · subst hq
    cases hidx : acc.findObjectIdx? q with
    | none =>
      have : acc.findObject? q = none := by unfold Game.findObject?; rw [hidx]
      rw [this] at hzero; cases hzero
    | some i => exact clearOneDamage_damage_self acc q i hidx
  · rw [clearOneDamage_findObject?_other acc id q hq]; exact hzero

private theorem foldl_clearOneDamage_preserves_zero (ls : List ObjectId) (acc : Game) (q : ObjectId)
    (hzero : (acc.findObject? q).map (·.status.damage) = some 0) :
    ((ls.foldl clearOneDamage acc).findObject? q).map (·.status.damage) = some 0 := by
  induction ls generalizing acc with
  | nil => exact hzero
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (clearOneDamage acc x) (clearOneDamage_preserves_zero_damage acc x q hzero)

private theorem foldl_clearOneDamage_mem (ls : List ObjectId) (acc : Game) (q : ObjectId)
    (hmem : q ∈ ls) (hidx : (acc.findObjectIdx? q).isSome = true) :
    ((ls.foldl clearOneDamage acc).findObject? q).map (·.status.damage) = some 0 := by
  induction ls generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · cases hq : acc.findObjectIdx? q with
      | none => rw [hq] at hidx; cases hidx
      | some i =>
        exact foldl_clearOneDamage_preserves_zero xs (clearOneDamage acc q) q
          (clearOneDamage_damage_self acc q i hq)
    · exact ih (clearOneDamage acc x)
        htail (by rw [clearOneDamage_findObjectIdx?]; exact hidx)

private theorem foldl_clearOneDamage_not_mem (ls : List ObjectId) (acc : Game) (q : ObjectId)
    (hnot : q ∉ ls) :
    (ls.foldl clearOneDamage acc).findObject? q = acc.findObject? q := by
  induction ls generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : q ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnotTail : q ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    rw [ih (clearOneDamage acc x) hnotTail]
    exact clearOneDamage_findObject?_other acc x q hne

/-- CR 701.69a: Applying `DamageEvent.markedCleared #[id]` resets `id`'s marked damage to `0`
while preserving its counters (including `-1 / -1`, loyalty, and defense counters), zone,
controller, and all non-damage status fields. -/
theorem Game.applyDamageEvent_markedCleared_singleton (g : Game) (id : ObjectId) (i : Nat)
    (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    (g.applyDamageEvent (.markedCleared #[id])).findObject? id =
      some { o with status := { o.status with damage := 0 } } := by
  have hEq : g.applyDamageEvent (.markedCleared #[id]) = clearOneDamage g id := by
    change (#[id].foldl clearOneDamage g) = clearOneDamage g id
    rw [← Array.foldl_toList]
    rfl
  rw [hEq]
  exact clearOneDamage_findObject?_self g id i hidx

/-- CR 701.69a: Applying `DamageEvent.markedCleared #[id]` preserves every other object
`otherId ≠ id` verbatim. -/
theorem Game.applyDamageEvent_markedCleared_singleton_other (g : Game) (id otherId : ObjectId)
    (hne : otherId ≠ id) :
    (g.applyDamageEvent (.markedCleared #[id])).findObject? otherId = g.findObject? otherId := by
  have hEq : g.applyDamageEvent (.markedCleared #[id]) = clearOneDamage g id := by
    change (#[id].foldl clearOneDamage g) = clearOneDamage g id
    rw [← Array.foldl_toList]
    rfl
  rw [hEq]
  exact clearOneDamage_findObject?_other g id otherId hne

/-- CR 701.69a / 120.3c–e,h: Clearing marked damage never modifies counters on the permanent
(including `-1 / -1`, `+1 / +1`, loyalty, and defense counters). -/
theorem Game.applyDamageEvent_markedCleared_singleton_preserves_counters (g : Game)
    (id : ObjectId) (i : Nat) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    ((g.applyDamageEvent (.markedCleared #[id])).findObject? id).map (·.status.counters) =
      some g.objects[i].status.counters := by
  intro hi
  rw [applyDamageEvent_markedCleared_singleton g id i hidx]
  rfl

/-- CR 701.69a / 514.2: For any `id ∈ ids` present in `g`, `applyDamageEvent (.markedCleared ids)`
sets `id`'s marked damage to `0`. -/
theorem Game.applyDamageEvent_markedCleared_mem (g : Game) (ids : Array ObjectId) (id : ObjectId)
    (hmem : id ∈ ids) (hidx : (g.findObjectIdx? id).isSome = true) :
    ((g.applyDamageEvent (.markedCleared ids)).findObject? id).map (·.status.damage) = some 0 := by
  change ((ids.foldl clearOneDamage g).findObject? id).map (·.status.damage) = some 0
  rw [← Array.foldl_toList]
  exact foldl_clearOneDamage_mem ids.toList g id (Array.mem_toList_iff.mpr hmem) hidx

/-- CR 701.69a / 514.2: For any `id ∉ ids`, `applyDamageEvent (.markedCleared ids)` leaves
`id` completely unchanged. -/
theorem Game.applyDamageEvent_markedCleared_not_mem (g : Game) (ids : Array ObjectId) (id : ObjectId)
    (hnot : id ∉ ids) :
    (g.applyDamageEvent (.markedCleared ids)).findObject? id = g.findObject? id := by
  change (ids.foldl clearOneDamage g).findObject? id = g.findObject? id
  rw [← Array.foldl_toList]
  exact foldl_clearOneDamage_not_mem ids.toList g id (by simpa [Array.mem_toList_iff] using hnot)

/-- `DamageEvent.markedCleared` preserves full `StateIndex.Valid`. -/
theorem Game.applyDamageEvent_markedCleared_preserves_indexValid {g : Game} (ids : Array ObjectId)
    (hval : g.stateIndex.Valid g.objects g.events)
    (hdist : ∀ i j, (hi : i < g.objects.size) → (hj : j < g.objects.size) →
      g.objects[i].id = g.objects[j].id → i = j) :
    (g.applyDamageEvent (.markedCleared ids)).stateIndex.Valid
      (g.applyDamageEvent (.markedCleared ids)).objects
      (g.applyDamageEvent (.markedCleared ids)).events :=
  applyDamageEvent_preserves_indexValid (.markedCleared ids) hval hdist

/-- CR 701.69a: Applying `DamageEvent.markedRemoved id amt` subtracts `amt` from `id`'s marked
damage, clamping cleanly at `0`, while preserving all other fields on the permanent. -/
theorem Game.applyDamageEvent_markedRemoved_exact (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    let rem : Int := o.status.damage - (amt : Int)
    let dmg' : Int := if rem < 0 then 0 else rem
    (g.applyDamageEvent (.markedRemoved id amt)).findObject? id =
      some { o with status := { o.status with damage := dmg' } } := by
  intro hi o rem dmg'
  have hid : o.id = id := g.findObjectIdx?_get_id id i hidx
  have hstep : g.applyDamageEvent (.markedRemoved id amt) =
      g.setObjectAt i { o with status := { o.status with damage := dmg' } } hi rfl rfl := by
    unfold applyDamageEvent
    dsimp only
    split
    · rename_i j hj
      have : j = i := by rw [hidx] at hj; cases hj; rfl
      subst this; rfl
    · rename_i hnone
      rw [hidx] at hnone; cases hnone
  rw [hstep]
  have hidx' : g.findObjectIdx? o.id = some i := by rw [hid]; exact hidx
  simpa [hid] using findObject?_setObjectAt_self_hl g i
    { o with status := { o.status with damage := dmg' } } hi rfl rfl hidx'

/-- CR 701.69a: Healing `amt ≤ o.status.damage` marked damage reduces `status.damage` by
exactly `amt`. -/
theorem Game.applyDamageEvent_markedRemoved_reduces_exact (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i)
    (hle : (amt : Int) ≤ (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage) :
    ((g.applyDamageEvent (.markedRemoved id amt)).findObject? id).map (·.status.damage) =
      some ((g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage - (amt : Int)) := by
  rw [applyDamageEvent_markedRemoved_exact g id amt i hidx]
  dsimp only [Option.map_some]
  congr 1
  split <;> omega

/-- CR 701.69a: Healing `amt ≥ o.status.damage` marked damage clamps `status.damage` to `0`
(never negative). -/
theorem Game.applyDamageEvent_markedRemoved_clamp_zero (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i)
    (hge : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage ≤ (amt : Int)) :
    ((g.applyDamageEvent (.markedRemoved id amt)).findObject? id).map (·.status.damage) = some 0 := by
  rw [applyDamageEvent_markedRemoved_exact g id amt i hidx]
  dsimp only [Option.map_some]
  congr 1
  split
  · rfl
  · omega

/-- CR 701.69a: `DamageEvent.markedRemoved` always leaves marked damage non-negative (`≥ 0`). -/
theorem Game.applyDamageEvent_markedRemoved_nonneg (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i) :
    ∃ o', (g.applyDamageEvent (.markedRemoved id amt)).findObject? id = some o' ∧
      0 ≤ o'.status.damage := by
  rw [applyDamageEvent_markedRemoved_exact g id amt i hidx]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split <;> omega

/-- CR 701.69a: Removing `0` marked damage from a permanent with non-negative damage leaves
its marked damage unchanged. -/
theorem Game.applyDamageEvent_markedRemoved_zero_nonneg (g : Game) (id : ObjectId)
    (i : Nat) (hidx : g.findObjectIdx? id = some i)
    (hnn : 0 ≤ (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage) :
    ((g.applyDamageEvent (.markedRemoved id 0)).findObject? id).map (·.status.damage) =
      some (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage := by
  rw [applyDamageEvent_markedRemoved_exact g id 0 i hidx]
  dsimp only [Option.map_some]
  congr 1
  split <;> omega

/-- CR 701.69a: Applying `DamageEvent.markedRemoved id amt` leaves every other object
`otherId ≠ id` verbatim. -/
theorem Game.applyDamageEvent_markedRemoved_other (g : Game) (id otherId : ObjectId) (amt : Nat)
    (hne : otherId ≠ id) :
    (g.applyDamageEvent (.markedRemoved id amt)).findObject? otherId = g.findObject? otherId := by
  unfold applyDamageEvent
  dsimp only
  split
  · rename_i i hidx
    have hid : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).id = id :=
      g.findObjectIdx?_get_id id i hidx
    apply findObject?_setObjectAt_other_hl
    rw [hid]
    exact hne
  · rfl

/-- CR 701.69a / 120.3c–e,h: Removing marked damage via `markedRemoved` never alters counters
on the permanent (including `-1 / -1`, `+1 / +1`, loyalty, and defense counters). -/
theorem Game.applyDamageEvent_markedRemoved_preserves_counters (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i) :
    ((g.applyDamageEvent (.markedRemoved id amt)).findObject? id).map (·.status.counters) =
      some (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.counters := by
  rw [applyDamageEvent_markedRemoved_exact g id amt i hidx]
  rfl

/-- Applying `DamageEvent.markedRemoved` for a missing `ObjectId` is an exact no-op. -/
theorem Game.applyDamageEvent_markedRemoved_missing_noop (g : Game) (id : ObjectId) (amt : Nat)
    (hmiss : g.findObjectIdx? id = none) :
    g.applyDamageEvent (.markedRemoved id amt) = g := by
  unfold applyDamageEvent
  dsimp only
  split
  · rename_i i hi; rw [hmiss] at hi; cases hi
  · rfl

/-- `DamageEvent.markedRemoved` preserves full `StateIndex.Valid`. -/
theorem Game.applyDamageEvent_markedRemoved_preserves_indexValid {g : Game} (id : ObjectId) (amt : Nat)
    (hval : g.stateIndex.Valid g.objects g.events)
    (hdist : ∀ i j, (hi : i < g.objects.size) → (hj : j < g.objects.size) →
      g.objects[i].id = g.objects[j].id → i = j) :
    (g.applyDamageEvent (.markedRemoved id amt)).stateIndex.Valid
      (g.applyDamageEvent (.markedRemoved id amt)).objects
      (g.applyDamageEvent (.markedRemoved id amt)).events :=
  applyDamageEvent_preserves_indexValid (.markedRemoved id amt) hval hdist

/-- `Game.applyChange` on `.rules (.damage (.markedCleared #[id]))` delegates directly to
`applyDamageEvent` and clears `id`'s marked damage to `0`. -/
theorem Game.applyChange_damageMarkedCleared_singleton (g : Game) (id : ObjectId) (i : Nat)
    (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    (g.applyChange (.rules (.damage (.markedCleared #[id])))).findObject? id =
      some { o with status := { o.status with damage := 0 } } := by
  unfold applyChange applyRulesEvent
  exact applyDamageEvent_markedCleared_singleton g id i hidx

/-- `Game.applyChange` on `.rules (.damage (.markedRemoved id amt))` delegates directly to
`applyDamageEvent` and subtracts `amt` (clamping at `0`). -/
theorem Game.applyChange_damageMarkedRemoved_exact (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    let rem : Int := o.status.damage - (amt : Int)
    let dmg' : Int := if rem < 0 then 0 else rem
    (g.applyChange (.rules (.damage (.markedRemoved id amt)))).findObject? id =
      some { o with status := { o.status with damage := dmg' } } := by
  unfold applyChange applyRulesEvent
  exact applyDamageEvent_markedRemoved_exact g id amt i hidx

/-! ### 3. CR 701.69a Passive Controller Attribution (`EventCause.withOneShotController` & `Game.healDamageCause`) -/

/-- `EventCause.withOneShotController` rewrites the one-shot controller while preserving effect ID
and source object. -/
theorem EventCause.withOneShotController_oneShotEffect (eid : Option EffectId)
    (src : Option ObjectId) (oldCtrl : Option PlayerId) (ctrl : PlayerId) :
    EventCause.withOneShotController (.oneShotEffect eid src oldCtrl) ctrl =
      .oneShotEffect eid src (some ctrl) := rfl

/-- `EventCause.withOneShotController` recurses cleanly through `.replaced` wrappers. -/
theorem EventCause.withOneShotController_replaced (rid : ReplacementId) (inner : EventCause)
    (ctrl : PlayerId) :
    EventCause.withOneShotController (.replaced rid inner) ctrl =
      .replaced rid (EventCause.withOneShotController inner ctrl) := rfl

/-- `EventCause.withOneShotController` leaves turn-based causes unchanged. -/
theorem EventCause.withOneShotController_turnBased (tba : TurnBasedAction) (ctrl : PlayerId) :
    EventCause.withOneShotController (.turnBased tba) ctrl = .turnBased tba := rfl

/-- CR 701.69a: Active-voice healing (`passive = false`) preserves the resolving effect's `cause`. -/
theorem Game.healDamageCause_active (g : Game) (o : GameObject) (cause : EventCause) :
    g.healDamageCause o cause false = cause := rfl

/-- CR 701.69a sentence 2: Passive `"is healed"` (`passive = true`) attributes one-shot damage
removal to the damaged permanent's controller `ctrl` (`g.controllerOf o = some ctrl`). -/
theorem Game.healDamageCause_passive_controlled (g : Game) (o : GameObject)
    (eid : Option EffectId) (src : Option ObjectId) (spellCtrl : Option PlayerId)
    (permCtrl : PlayerId) (hctrl : g.controllerOf o = some permCtrl) :
    g.healDamageCause o (.oneShotEffect eid src spellCtrl) true =
      .oneShotEffect eid src (some permCtrl) := by
  simp [healDamageCause, hctrl, EventCause.withOneShotController]

/-- When a permanent has no controller (`g.controllerOf o = none`), `healDamageCause` preserves
`cause` cleanly. -/
theorem Game.healDamageCause_passive_uncontrolled (g : Game) (o : GameObject)
    (cause : EventCause) (hnone : g.controllerOf o = none) :
    g.healDamageCause o cause true = cause := by
  simp [healDamageCause, hnone]

/-! ### 4. One-Shot Runtime Helpers (`healPermanentDamage`, `healPermanentsDamage`, `execPermanent`) -/

/-- CR 701.69a / 110.1 / 702.26b: An object not phased in on the battlefield (any non-battlefield
zone or a phased-out permanent) cannot be healed — exact no-op returning `(g, 0)`. -/
theorem Game.healPermanentDamage_notOnBattlefield (g : Game) (o : GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (hnot : o.isOnBattlefield = false) :
    g.healPermanentDamage o amount? cause passive = (g, 0) := by
  simp [healPermanentDamage, hnot]

/-- Healing a missing object is an exact no-op returning `(g, 0)`. -/
theorem Game.healPermanentDamage_missing (g : Game) (o : GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (hmiss : g.findObject? o.id = none) :
    g.healPermanentDamage o amount? cause passive = (g, 0) := by
  unfold healPermanentDamage
  split
  · rfl
  · simp [hmiss]

/-- CR 701.69a: Healing a permanent with no marked damage (`cur.status.damage ≤ 0`) is an exact
no-op returning `(g, 0)` (zero events emitted). -/
theorem Game.healPermanentDamage_zeroDamage (g : Game) (o cur : GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (hfind : g.findObject? o.id = some cur) (hdmg : cur.status.damage ≤ 0) :
    g.healPermanentDamage o amount? cause passive = (g, 0) := by
  unfold healPermanentDamage
  split
  · rfl
  · simp [hfind, hdmg]

/-- CR 701.69a / 107.1b: Healing `0` damage (`amount? = some 0`) is an exact no-op returning
`(g, 0)` even on a damaged permanent. -/
theorem Game.healPermanentDamage_amountZero (g : Game) (o : GameObject)
    (cause : EventCause) (passive : Bool) :
    g.healPermanentDamage o (some 0) cause passive = (g, 0) := by
  unfold healPermanentDamage
  by_cases ho : (!o.isOnBattlefield) = true
  · simp only [ho, ↓reduceIte]
  · simp only [ho, Bool.false_eq_true, ↓reduceIte]
    cases g.findObject? o.id with
    | none => rfl
    | some cur =>
      by_cases hcur : (!cur.isOnBattlefield || decide (cur.status.damage ≤ 0)) = true
      · simp only [hcur, ↓reduceIte]
      · simp only [hcur, Bool.false_eq_true, ↓reduceIte]

/-- CR 701.69a / 120.6: Full one-shot healing (`amount? = none`) on any live phased-in battlefield
permanent (creature or noncreature with marked damage) with `cur.status.damage > 0` records
`GameEvent.damageMarkedCleared` with `g.healDamageCause cur cause passive` and returns
`cur.status.damage.toNat`. -/
theorem Game.healPermanentDamage_all_damaged (g : Game) (o cur : GameObject)
    (cause : EventCause) (passive : Bool)
    (hoBf : o.isOnBattlefield = true) (hfind : g.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true) (hpos : cur.status.damage > 0) :
    let effCause := g.healDamageCause cur cause passive
    let g1 := g.record (GameEvent.damageMarkedCleared g.turnNumber #[cur.id] (cause := effCause))
    g.healPermanentDamage o none cause passive =
      (g1.logMsg s!"All damage marked on {g.name cur} is healed", cur.status.damage.toNat) := by
  have hnotle : ¬(cur.status.damage ≤ 0) := by omega
  simp [healPermanentDamage, hoBf, hfind, hcurBf, hnotle]

/-- CR 701.69a / 120.6: Partial one-shot healing (`amount? = some (n + 1)`) on any live phased-in
battlefield permanent with `cur.status.damage > 0` records `GameEvent.damageMarkedRemoved` for
`rem = min cur.status.damage.toNat (n + 1)` with `g.healDamageCause cur cause passive` and
returns `rem`. -/
theorem Game.healPermanentDamage_partial_damaged (g : Game) (o cur : GameObject)
    (n : Nat) (cause : EventCause) (passive : Bool)
    (hoBf : o.isOnBattlefield = true) (hfind : g.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true) (hpos : cur.status.damage > 0) :
    let effCause := g.healDamageCause cur cause passive
    let rem := min cur.status.damage.toNat (n + 1)
    let g1 := g.record (GameEvent.damageMarkedRemoved g.turnNumber cur.id rem (cause := effCause))
    g.healPermanentDamage o (some (n + 1)) cause passive =
      (g1.logMsg s!"{rem} damage marked on {g.name cur} is healed", rem) := by
  have hnotle : ¬(cur.status.damage ≤ 0) := by omega
  simp [healPermanentDamage, hoBf, hfind, hcurBf, hnotle]

private theorem pushEvent_findObjectIdx?_hl (g : Game) (e : GameEvent) (q : ObjectId) :
    (g.pushEvent e).findObjectIdx? q = g.findObjectIdx? q := by
  have hobj : (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
      (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
      (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
    unfold Game.pushEvent
    dsimp only
    split
    · exact StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
  have hfindSlot : (g.pushEvent e).stateIndex.findObjIdx? q = g.stateIndex.findObjIdx? q := by
    unfold StateIndex.findObjIdx?
    rw [hobj.2.1, hobj.2.2]
  unfold Game.findObjectIdx?
  dsimp only
  have hobjs : (g.pushEvent e).objects = g.objects := rfl
  rw [hobj.1, hfindSlot, hobjs]

private theorem pushEvent_findObject?_hl (g : Game) (e : GameEvent) (q : ObjectId) :
    (g.pushEvent e).findObject? q = g.findObject? q := by
  unfold Game.findObject?
  rw [pushEvent_findObjectIdx?_hl]
  rfl

private theorem logMsg_findObject?_hl (g : Game) (msg : String) (q : ObjectId) :
    (g.logMsg msg).findObject? q = g.findObject? q := by
  simp only [Game.logMsg, Game.change, Game.applyEngineEvent, GameEvent.change,
    Game.applyChange, Game.applyEngineChange]
  exact pushEvent_findObject?_hl g (GameEvent.engine g.turnNumber (.logMsg msg)) q

private theorem applyDamageEvent_congr_findObject?_hl (g1 g2 : Game) (de : DamageEvent)
    (hobjs : g1.objects = g2.objects)
    (hidx : ∀ z, g1.findObjectIdx? z = g2.findObjectIdx? z) (q : ObjectId) :
    (g1.applyDamageEvent de).findObject? q = (g2.applyDamageEvent de).findObject? q := by
  cases de with
  | dealt _ | prevented _ _ _ =>
    unfold Game.applyDamageEvent Game.findObject?
    rw [hidx q, hobjs]
  | marked oid amt =>
    unfold Game.applyDamageEvent
    dsimp only
    split <;> split
    · rename_i i1 h1 i2 h2
      have hiEq : i1 = i2 := by
        have := (hidx oid).symm.trans h1
        rw [h2] at this; cases this; rfl
      subst hiEq
      unfold Game.findObject?
      rw [setObjectAt_findObjectIdx?_hl, setObjectAt_findObjectIdx?_hl, hidx q]
      cases hq : g2.findObjectIdx? q with
      | none => rfl
      | some j =>
        have hlt1 : i1 < g1.objects.size := g1.findObjectIdx?_lt oid i1 h1
        have hlt2 : i1 < g2.objects.size := g2.findObjectIdx?_lt oid i1 h2
        have hget : g1.objects[i1]'hlt1 = g2.objects[i1]'hlt2 := by
          have := congrArg (fun arr => arr[i1]?) hobjs
          simp [hlt1, hlt2] at this; exact this
        show (g1.objects.set i1 _ hlt1)[j]? = (g2.objects.set i1 _ hlt2)[j]?
        by_cases hj : j = i1
        · subst hj
          rw [Array.getElem?_set_self hlt1, Array.getElem?_set_self hlt2]
          exact congrArg some (by simp [hget])
        · rw [Array.getElem?_set_ne hlt1 (Ne.symm hj), Array.getElem?_set_ne hlt2 (Ne.symm hj)]
          exact congrArg (fun arr => arr[j]?) hobjs
    · rename_i i1 h1 h2; rw [hidx oid] at h1; rw [h2] at h1; cases h1
    · rename_i h1 i2 h2; rw [hidx oid] at h1; rw [h2] at h1; cases h1
    · unfold Game.findObject?; rw [hidx q, hobjs]
  | markedCleared ids =>
    have hstep : ∀ (ls : List ObjectId) (a1 a2 : Game),
        a1.objects = a2.objects →
        (∀ z, a1.findObjectIdx? z = a2.findObjectIdx? z) →
        (ls.foldl clearOneDamage a1).objects = (ls.foldl clearOneDamage a2).objects ∧
        (∀ z, (ls.foldl clearOneDamage a1).findObjectIdx? z =
          (ls.foldl clearOneDamage a2).findObjectIdx? z) := by
      intro ls
      induction ls with
      | nil => intro a1 a2 ho hi'; exact ⟨ho, hi'⟩
      | cons x xs ih =>
        intro a1 a2 ho hi'
        simp only [List.foldl_cons]
        apply ih
        · unfold clearOneDamage
          split <;> split
          · rename_i j1 hx1 j2 hx2
            have hjEq : j1 = j2 := by
              have := (hi' x).symm.trans hx1
              rw [hx2] at this; cases this; rfl
            subst hjEq
            have hlt1 : j1 < a1.objects.size := a1.findObjectIdx?_lt x j1 hx1
            have hlt2 : j1 < a2.objects.size := a2.findObjectIdx?_lt x j1 hx2
            have hget : a1.objects[j1]'hlt1 = a2.objects[j1]'hlt2 := by
              have := congrArg (fun arr => arr[j1]?) ho
              simp [hlt1, hlt2] at this; exact this
            show a1.objects.set j1 _ hlt1 = a2.objects.set j1 _ hlt2
            apply Array.ext
            · simp [ho]
            · intro k hk1 hk2
              by_cases hkj : k = j1
              · subst hkj; simp [hget]
              · have hk1' : k < a1.objects.size := by simpa using hk1
                have hk2' : k < a2.objects.size := by simpa using hk2
                rw [Array.getElem_set_ne (h := Ne.symm hkj) (pj := hk1'),
                  Array.getElem_set_ne (h := Ne.symm hkj) (pj := hk2')]
                have heq : some (a1.objects[k]'hk1') = some (a2.objects[k]'hk2') := by
                  simpa [Array.getElem?_eq_getElem hk1', Array.getElem?_eq_getElem hk2'] using
                    congrArg (fun arr => arr[k]?) ho
                exact Option.some.inj heq
          · rename_i j1 hx1 hx2; rw [hi' x] at hx1; rw [hx2] at hx1; cases hx1
          · rename_i hx1 j2 hx2; rw [hi' x] at hx1; rw [hx2] at hx1; cases hx1
          · exact ho
        · intro z
          rw [clearOneDamage_findObjectIdx?, clearOneDamage_findObjectIdx?]
          exact hi' z
    have hres := hstep ids.toList g1 g2 hobjs hidx
    change (ids.foldl clearOneDamage g1).findObject? q = (ids.foldl clearOneDamage g2).findObject? q
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    unfold Game.findObject?
    rw [hres.2 q, hres.1]
  | markedRemoved oid amt =>
    by_cases hq : q = oid
    · subst hq
      cases h1 : g1.findObjectIdx? q with
      | none =>
        have h2 : g2.findObjectIdx? q = none := by rw [← hidx q, h1]
        rw [Game.applyDamageEvent_markedRemoved_missing_noop g1 q amt h1,
          Game.applyDamageEvent_markedRemoved_missing_noop g2 q amt h2]
        unfold Game.findObject?; rw [hidx q, hobjs]
      | some i =>
        have h2 : g2.findObjectIdx? q = some i := by rw [← hidx q, h1]
        rw [Game.applyDamageEvent_markedRemoved_exact g1 q amt i h1,
          Game.applyDamageEvent_markedRemoved_exact g2 q amt i h2]
        have hlt1 : i < g1.objects.size := g1.findObjectIdx?_lt q i h1
        have hlt2 : i < g2.objects.size := g2.findObjectIdx?_lt q i h2
        have hget : g1.objects[i]'hlt1 = g2.objects[i]'hlt2 := by
          have heq : some (g1.objects[i]'hlt1) = some (g2.objects[i]'hlt2) := by
            simpa [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2] using
              congrArg (fun arr => arr[i]?) hobjs
          exact Option.some.inj heq
        simp only [hget]
    · rw [Game.applyDamageEvent_markedRemoved_other g1 oid q amt hq,
        Game.applyDamageEvent_markedRemoved_other g2 oid q amt hq]
      unfold Game.findObject?; rw [hidx q, hobjs]

private theorem record_damage_inBatch_findObject?_hl (g : Game) (bid : BatchId)
    (bc : Option EventCause) (turn : Nat) (de : DamageEvent) (c : EventCause)
    (hbatch : g.currentBatch = some (bid, bc)) (q : ObjectId) :
    (g.record (GameEvent.rules turn (.damage de) c)).findObject? q =
      (g.applyDamageEvent de).findObject? q := by
  unfold Game.record Game.applyEvent
  rw [hbatch]
  unfold Game.applySingleRulesEventInBatch
  rw [hbatch]
  dsimp only [Option.map_some, Option.join_some]
  generalize g.resolveCauseInBatch bc c = r
  rcases r with ⟨cause', bumpId?, nextBatchCause?⟩
  dsimp only [GameEvent.change, Game.applyChange, Game.applyRulesEvent]
  cases bumpId? with
  | none =>
    apply applyDamageEvent_congr_findObject?_hl
    · rfl
    · intro z
      exact pushEvent_findObjectIdx?_hl g (.rules turn (.damage de) cause' (some bid)) z
  | some actualId =>
    apply applyDamageEvent_congr_findObject?_hl
    · rfl
    · intro z
      exact pushEvent_findObjectIdx?_hl g (.rules turn (.damage de) cause' (some bid)) z

/-- CR 701.69a: Full one-shot healing inside an open batch immediately sets the permanent's
marked damage to `0`. -/
theorem Game.healPermanentDamage_all_clears_damage_inBatch (g : Game) (o cur : GameObject)
    (cause : EventCause) (passive : Bool) (bid : BatchId) (bc : Option EventCause) (i : Nat)
    (hbatch : g.currentBatch = some (bid, bc))
    (hoBf : o.isOnBattlefield = true) (hidx : g.findObjectIdx? o.id = some i)
    (hcur : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = cur)
    (hcurBf : cur.isOnBattlefield = true) (hpos : cur.status.damage > 0) :
    ((g.healPermanentDamage o none cause passive).1.findObject? cur.id).map (·.status.damage) =
      some 0 := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfind : g.findObject? o.id = some cur := by
    unfold Game.findObject?; rw [hidx]; simp [hi, hcur]
  have hid : cur.id = o.id := g.findObject?_get_id o.id cur hfind
  have hidxCur : g.findObjectIdx? cur.id = some i := by rw [hid]; exact hidx
  rw [healPermanentDamage_all_damaged g o cur cause passive hoBf hfind hcurBf hpos]
  dsimp only
  rw [logMsg_findObject?_hl]
  dsimp only [GameEvent.damageMarkedCleared]
  rw [record_damage_inBatch_findObject?_hl g bid bc g.turnNumber (.markedCleared #[cur.id])
    (g.healDamageCause cur cause passive) hbatch cur.id]
  rw [applyDamageEvent_markedCleared_singleton g cur.id i hidxCur]
  rfl

/-- CR 701.69a: Partial one-shot healing (`some (n + 1)`) inside an open batch immediately
reduces the permanent's marked damage by `min cur.status.damage.toNat (n + 1)` (clamped at `0`). -/
theorem Game.healPermanentDamage_partial_reduces_damage_inBatch (g : Game) (o cur : GameObject)
    (n : Nat) (cause : EventCause) (passive : Bool)
    (bid : BatchId) (bc : Option EventCause) (i : Nat)
    (hbatch : g.currentBatch = some (bid, bc))
    (hoBf : o.isOnBattlefield = true) (hidx : g.findObjectIdx? o.id = some i)
    (hcur : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = cur)
    (hcurBf : cur.isOnBattlefield = true) (hpos : cur.status.damage > 0) :
    let rem : Nat := min cur.status.damage.toNat (n + 1)
    ((g.healPermanentDamage o (some (n + 1)) cause passive).1.findObject? cur.id).map (·.status.damage) =
      some (cur.status.damage - (rem : Int)) := by
  intro rem
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfind : g.findObject? o.id = some cur := by
    unfold Game.findObject?; rw [hidx]; simp [hi, hcur]
  have hid : cur.id = o.id := g.findObject?_get_id o.id cur hfind
  have hidxCur : g.findObjectIdx? cur.id = some i := by rw [hid]; exact hidx
  rw [healPermanentDamage_partial_damaged g o cur n cause passive hoBf hfind hcurBf hpos]
  dsimp only
  rw [logMsg_findObject?_hl]
  dsimp only [GameEvent.damageMarkedRemoved]
  rw [record_damage_inBatch_findObject?_hl g bid bc g.turnNumber (.markedRemoved cur.id rem)
    (g.healDamageCause cur cause passive) hbatch cur.id]
  rw [applyDamageEvent_markedRemoved_exact g cur.id rem i hidxCur]
  simp only [Option.map_some, hcur]
  congr 1
  have hle : (rem : Int) ≤ cur.status.damage := by
    dsimp only [rem]
    omega
  split <;> omega

/-- `Game.healPermanentsDamage` on an empty array is an exact no-op returning `(g, #[], 0)`. -/
theorem Game.healPermanentsDamage_empty (g : Game) (amount? : Option Nat)
    (cause : EventCause) (passive : Bool) :
    g.healPermanentsDamage #[] amount? cause passive = (g, #[], 0) := rfl

/-- `Game.healPermanentsDamage` on a singleton array records `o.id` and `rem` whenever
`healPermanentDamage` removed `rem > 0` damage. -/
theorem Game.healPermanentsDamage_singleton_damaged (g : Game) (o : GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (g' : Game) (rem : Nat)
    (hstep : g.healPermanentDamage o amount? cause passive = (g', rem)) (hpos : rem > 0) :
    g.healPermanentsDamage #[o] amount? cause passive = (g', #[o.id], rem) := by
  simp [healPermanentsDamage, hstep, hpos]

/-- `Game.healPermanentsDamage` on a singleton array omits `o.id` whenever `healPermanentDamage`
removed `0` damage. -/
theorem Game.healPermanentsDamage_singleton_noop (g : Game) (o : GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (hstep : g.healPermanentDamage o amount? cause passive = (g, 0)) :
    g.healPermanentsDamage #[o] amount? cause passive = (g, #[], 0) := by
  simp [healPermanentsDamage, hstep]

/-- CR 701.69a / 107.1b: `healPermanentsDamage` with `amount? = some 0` across ANY array of
permanents is an exact no-op returning `(g, #[], 0)`. -/
theorem Game.healPermanentsDamage_amountZero (g : Game) (objs : Array GameObject)
    (cause : EventCause) (passive : Bool) :
    g.healPermanentsDamage objs (some 0) cause passive = (g, #[], 0) := by
  unfold Game.healPermanentsDamage
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject),
      ls.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
        let (gCur, ids, tot) := acc
        let (gNext, rem) := gCur.healPermanentDamage o (some 0) cause passive
        if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) (g, #[], 0) =
      (g, #[], 0) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons]
      dsimp only
      rw [Game.healPermanentDamage_amountZero]
      exact ih
  exact h objs.toList

/-- CR 701.69a / 110.1 / 702.26b: `healPermanentsDamage` across ANY array of objects where none
is phased in on the battlefield is an exact no-op returning `(g, #[], 0)`. -/
theorem Game.healPermanentsDamage_all_nonBattlefield_noop (g : Game) (objs : Array GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool)
    (hall : ∀ o ∈ objs, o.isOnBattlefield = false) :
    g.healPermanentsDamage objs amount? cause passive = (g, #[], 0) := by
  unfold Game.healPermanentsDamage
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject), (∀ o ∈ ls, o.isOnBattlefield = false) →
      ls.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
        let (gCur, ids, tot) := acc
        let (gNext, rem) := gCur.healPermanentDamage o amount? cause passive
        if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) (g, #[], 0) =
      (g, #[], 0) := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons,
        Game.healPermanentDamage_notOnBattlefield g x amount? cause passive (hls x List.mem_cons_self)]
      exact ih (fun o ho => hls o (List.mem_cons_of_mem x ho))
  exact h objs.toList (fun o ho => hall o (Array.mem_toList_iff.mp ho))

/-- Every `id` recorded in the healed-IDs array returned by `healPermanentsDamage` belongs to
some object in `objs`. -/
theorem Game.healPermanentsDamage_ids_subset (g : Game) (objs : Array GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool) :
    ∀ id ∈ (g.healPermanentsDamage objs amount? cause passive).2.1,
      ∃ o ∈ objs, o.id = id := by
  unfold Game.healPermanentsDamage
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject) (acc : Game × Array ObjectId × Nat),
      (∀ id ∈ acc.2.1, ∃ o ∈ objs, o.id = id) →
      (∀ o ∈ ls, o ∈ objs) →
      ∀ id ∈ (ls.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
        let (gCur, ids, tot) := acc
        let (gNext, rem) := gCur.healPermanentDamage o amount? cause passive
        if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) acc).2.1,
      ∃ o ∈ objs, o.id = id := by
    intro ls
    induction ls with
    | nil => intro acc hacc _ id hid; exact hacc id hid
    | cons x xs ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons]
      apply ih
      · intro id hid
        split at hid
        · dsimp only at hid
          rcases Array.mem_push.mp hid with hprev | rfl
          · exact hacc id hprev
          · exact ⟨x, hsub x List.mem_cons_self, rfl⟩
        · exact hacc id hid
      · intro o ho; exact hsub o (List.mem_cons_of_mem x ho)
  exact h objs.toList (g, #[], 0) (fun _ hid => by simp at hid) (fun o ho => Array.mem_toList_iff.mp ho)

/-- Across ANY array of permanents, `healPermanentsDamage` removes `0` total damage if and only
if the healed-IDs array is empty (justifying `StepOutcome.succeeded := !healedIds.isEmpty`). -/
theorem Game.healPermanentsDamage_tot_eq_zero_iff_ids_empty (g : Game) (objs : Array GameObject)
    (amount? : Option Nat) (cause : EventCause) (passive : Bool) :
    (g.healPermanentsDamage objs amount? cause passive).2.2 = 0 ↔
      (g.healPermanentsDamage objs amount? cause passive).2.1 = #[] := by
  unfold Game.healPermanentsDamage
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject) (acc : Game × Array ObjectId × Nat),
      (acc.2.2 = 0 ↔ acc.2.1 = #[]) →
      ((ls.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
        let (gCur, ids, tot) := acc
        let (gNext, rem) := gCur.healPermanentDamage o amount? cause passive
        if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) acc).2.2 = 0 ↔
       (ls.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
        let (gCur, ids, tot) := acc
        let (gNext, rem) := gCur.healPermanentDamage o amount? cause passive
        if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) acc).2.1 = #[]) := by
    intro ls
    induction ls with
    | nil => intro acc hiff; exact hiff
    | cons x xs ih =>
      intro acc hiff
      simp only [List.foldl_cons]
      apply ih
      rcases acc with ⟨gCur, ids, tot⟩
      dsimp only at hiff ⊢
      split
      · rename_i hpos
        constructor
        · intro hsum; dsimp only at hsum; omega
        · intro hemp
          dsimp only at hemp
          have : (ids.push x.id).size = 0 := by rw [hemp]; rfl
          simp at this
      · exact hiff
  exact h objs.toList (g, #[], 0) ⟨fun _ => rfl, fun _ => rfl⟩

/-- CR 701.69a / 107.1b: Executing `PermanentOp.healDamage objs (some v) passive` when `v`
evaluates to `≤ 0` is an exact state no-op returning `succeeded := false`. -/
theorem Game.execPermanent_healDamage_zero_val (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (v : ValueExpr) (passive : Bool)
    (hle : EvalExpr.evalValue g (interpEnv g ctx) v ≤ 0) :
    execPermanent g ctx (.healDamage objs (some v) passive) =
      (g, some { objects := #[], succeeded := false }, #[]) := by
  rw [execPermanent_healDamage]
  have htoNat : (EvalExpr.evalValue g (interpEnv g ctx) v).toNat = 0 := by omega
  simp [htoNat, healPermanentsDamage_amountZero]

/-- CR 701.69a / 110.1 / 702.26b: Executing `PermanentOp.healDamage objs amount? passive` when
no live phased-in battlefield permanent matches `objs` is an exact state no-op returning
`succeeded := false`. -/
theorem Game.execPermanent_healDamage_empty_live (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool)
    (hempty : (resolveLiveObjects g (interpEnv g ctx) objs).filter (·.isOnBattlefield) = #[]) :
    execPermanent g ctx (.healDamage objs amount? passive) =
      (g, some { objects := #[], succeeded := false }, #[]) := by
  rw [execPermanent_healDamage]
  simp [hempty, healPermanentsDamage_empty]

/-! ### 5. Static Replacement `healOtherDamageWhenDealt` & Simultaneous-Batch Safety -/

/-- Outside an open simultaneous batch (`g.currentBatch = none`), `dealtDamageToInCurrentBatch`
is always `false`. -/
theorem Game.dealtDamageToInCurrentBatch_none (g : Game) (id : ObjectId)
    (hnone : g.currentBatch = none) :
    g.dealtDamageToInCurrentBatch id = false := by
  simp [dealtDamageToInCurrentBatch, hnone]

/-- CR 120.4b / 510.2 / 701.69a: Once a positive `DamageEvent.dealt` packet targeting `id` has
been recorded in the currently open batch `bid`, `dealtDamageToInCurrentBatch id` returns `true`
so subsequent simultaneous damage packets in that same batch do not heal it. -/
theorem Game.dealtDamageToInCurrentBatch_after_dealt_in_batch (g : Game) (id : ObjectId)
    (bid : BatchId) (bc : Option EventCause) (startIdx : Nat) (k : Nat)
    (hbatch : g.currentBatch = some (bid, bc))
    (hstart : g.openBatch.startIdx? = some startIdx)
    (hk_ge : startIdx ≤ k) (hk_lt : k < g.events.size)
    (turn : Nat) (srcEo recEo : EventObject) (amt : Nat) (combat : Bool) (excess : Nat)
    (c : EventCause)
    (hev : g.events[k]'hk_lt =
      .rules turn (.damage (.dealt #[
        { source := srcEo, recipient := .permanent recEo,
          amount := amt, combat := combat, excess := excess }])) c (some bid))
    (hpos : amt > 0) (hid : recEo.id = some id) :
    g.dealtDamageToInCurrentBatch id = true := by
  unfold dealtDamageToInCurrentBatch
  rw [hbatch, hstart]
  simp only [Option.getD_some]
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨g.events[k]'hk_lt, ?_, ?_⟩
  · rw [Array.mem_toList_iff]
    have hidx : k - startIdx < (g.events.extract startIdx g.events.size).size := by
      simp only [Array.size_extract]
      omega
    have hget : (g.events.extract startIdx g.events.size)[k - startIdx]'hidx = g.events[k]'hk_lt := by
      rw [Array.getElem_extract]
      congr 1
      omega
    rw [← hget]
    exact Array.getElem_mem hidx
  · rw [hev]
    have hbid : (some bid == some bid) = true := by
      cases bid with | mk raw =>
      change (raw == raw) = true
      exact beq_self_eq_true raw
    have hidB : (recEo.id == some id) = true := by
      rw [hid]
      cases id with | mk raw =>
      change (raw == raw) = true
      exact beq_self_eq_true raw
    simp only [GameEvent.batch, GameEvent.change, hbid, Bool.true_and]
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨_, List.mem_cons_self, by simp [hpos, hidB]⟩

/-- When `g.battlefieldAndEmblems` is empty, `hasHealOtherDamageWhenDealt` is `false`. -/
theorem Game.hasHealOtherDamageWhenDealt_empty_board (g : Game) (o : GameObject)
    (hempty : g.battlefieldAndEmblems = #[]) :
    g.hasHealOtherDamageWhenDealt o = false := by
  simp [hasHealOtherDamageWhenDealt, hempty]

/-- CR 701.69a / 614.1a / 114.4: Any phased-in battlefield permanent or command-zone emblem
`src ∈ g.battlefieldAndEmblems` carrying `.replacement cond? (.healOtherDamageWhenDealt subj)`
whose `ruleScopeMatches` and `cond?` hold for `o` makes `g.hasHealOtherDamageWhenDealt o = true`
(covering `.self`, non-`.self` `.matching`, and command-zone emblems uniformly). -/
theorem Game.hasHealOtherDamageWhenDealt_of_matching (g : Game) (src o : GameObject)
    (cond? : Option Condition) (subj : StaticSubject)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : StaticAbility.replacement cond? (.healOtherDamageWhenDealt subj) ∈ g.staticAbilities src)
    (hmatch : g.ruleScopeMatches src ((g.controllerOf src).getD src.owner) o none subj = true)
    (hcond : cond?.all (EvalExpr.evalCondition g
      { controller := (g.controllerOf src).getD src.owner, sourceId := some src.id }) = true) :
    g.hasHealOtherDamageWhenDealt o = true := by
  unfold hasHealOtherDamageWhenDealt
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hsrc, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.replacement cond? (.healOtherDamageWhenDealt subj), Array.mem_toList_iff.mpr hab, ?_⟩
  simp [StaticAbility.anyReplacement, StaticReplacementSpec.flatten, hmatch, hcond]

/-- CR 120.8 / 701.69a: Zero (e.g. fully prevented) damage in `applyMarkedDamage` is an exact
no-op and NEVER heals prior marked damage. -/
theorem Game.applyMarkedDamage_zero_noop_heal (g : Game) (o : GameObject) (srcEvent : EventObject)
    (combat : Bool) (dmgCause : EventCause) (msg : String) (infect deathtouch : Bool) :
    g.applyMarkedDamage o srcEvent 0 combat dmgCause msg infect deathtouch = g := by
  unfold applyMarkedDamage
  simp

private def damageExcessHl (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (deathtouch : Bool := false) : Nat :=
  g.computeDamageExcess o srcEvent amt deathtouch

/-- CR 701.69a / 614.1a (*Wolverine, Fierce Fighter*): When positive sequential damage (`amt > 0`,
not yet dealt damage in the current simultaneous batch) is dealt to a damaged permanent `o`
(`o.status.damage > 0`) covered by `hasHealOtherDamageWhenDealt`, `applyMarkedDamage` first
records `GameEvent.damageMarkedCleared` (attributed via `healDamageCause o dmgCause true`) before
recording the new damage event. -/
theorem Game.applyMarkedDamage_healOther_sequential (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (msg : String) (infect deathtouch : Bool)
    (hpos : amt > 0) (hdmg : o.status.damage > 0)
    (hnotBatch : g.dealtDamageToInCurrentBatch o.id = false)
    (hheal : g.hasHealOtherDamageWhenDealt o = true) :
    let gClear := g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id]
      (cause := g.healDamageCause o dmgCause true))
    let o1 := (gClear.findObject? o.id).getD o
    let excess := gClear.computeDamageExcess o1 srcEvent amt deathtouch
    let gDmg := gClear.record (GameEvent.damaged gClear.turnNumber srcEvent (gClear.snapshot o1)
      amt combat (cause := dmgCause) (excess := excess))
    g.applyMarkedDamage o srcEvent amt combat dmgCause msg infect deathtouch =
      (let g2 :=
        if gDmg.isCreature o1 then
          if infect then
            let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
            gDmg.recordPutCounters o1.id .minusOneMinusOne amt (byPlayer := putter) (cause := some dmgCause)
          else
            gDmg.record (GameEvent.damageMarked gDmg.turnNumber o1.id amt (cause := dmgCause))
        else gDmg
      let g3 :=
        match g2.findObject? o1.id with
        | some cur =>
          let gL :=
            if cur.isOnBattlefield && g2.isPlaneswalker cur then
              let curLoyalty := cur.status.counterCount .loyalty
              let keepOne : Bool := curLoyalty > 0 && amt ≥ curLoyalty && g2.keepOneLoyaltyOnFatalDamage cur
              let lose := if keepOne then curLoyalty - 1 else min amt curLoyalty
              if lose > 0 then
                g2.recordRemoveCounters cur.id .loyalty lose (noActor := true) (cause := some dmgCause)
              else g2
            else g2
          match gL.findObject? o1.id with
          | some curB =>
            if curB.isOnBattlefield && gL.isBattle curB then
              let lose := min amt (curB.status.counterCount .defense)
              if lose > 0 then
                gL.recordRemoveCounters curB.id .defense lose (noActor := true) (cause := some dmgCause)
              else gL
            else gL
          | none => gL
        | none => g2
      if !msg.isEmpty then g3.logMsg msg else g3) := by
  unfold applyMarkedDamage
  simp only [hpos, hdmg, hnotBatch, hheal, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rfl

/-- CR 510.2 / 701.69a: When `o` has ALREADY been dealt damage in the current simultaneous batch
(`dealtDamageToInCurrentBatch o.id = true`), `applyMarkedDamage` does NOT clear damage even if
`hasHealOtherDamageWhenDealt o = true` — simultaneous damage sources accumulate instead of
healing one another. -/
theorem Game.applyMarkedDamage_healOther_simultaneous_no_clear (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0) (hinBatch : g.dealtDamageToInCurrentBatch o.id = true)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      ∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" false false =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause)) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hpos, hinBatch, hfind, Option.getD_some, hmsg, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  dsimp only [damageExcessHl] at hcr hnotPwB ⊢
  rw [hcr]
  simp only [↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
      (cause := dmgCause) (excess := g.computeDamageExcess o srcEvent amt false))).record
      (GameEvent.damageMarked (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := g.computeDamageExcess o srcEvent amt false))).turnNumber
        o.id amt (cause := dmgCause))).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte, hf2, hnb]

/-- CR 701.69a: When `o` has no prior marked damage (`o.status.damage ≤ 0`), `applyMarkedDamage`
does not emit a spurious `damageMarkedCleared` event even when `hasHealOtherDamageWhenDealt o = true`. -/
theorem Game.applyMarkedDamage_healOther_undamaged_no_clear (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0) (hzero : o.status.damage ≤ 0)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      ∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" false false =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessHl g o srcEvent amt))
      g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause)) := by
  have hnotgt : ¬(o.status.damage > 0) := by omega
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hpos, hnotgt, decide_false, hfind, Option.getD_some, hmsg, Bool.not_true,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  dsimp only [damageExcessHl] at hcr hnotPwB ⊢
  rw [hcr]
  simp only [↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
      (cause := dmgCause) (excess := g.computeDamageExcess o srcEvent amt false))).record
      (GameEvent.damageMarked (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := g.computeDamageExcess o srcEvent amt false))).turnNumber
        o.id amt (cause := dmgCause))).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte, hf2, hnb]

/-! ### 6. SBA Interactions (CR 704.5g Lethal Damage vs. CR 704.5h Deathtouch) -/

/-- CR 701.69a / 704.5h: Recording `GameEvent.damageMarkedCleared` removes marked damage without
erasing `deathtouchDealtSinceLastSba` (CR 704.5h depends on having been dealt damage by a source
with deathtouch since the last SBA check). -/
theorem Game.deathtouchDealtSinceLastSba_preserves_after_markedCleared (g g' : Game)
    (id : ObjectId) (turn : Nat) (oids : Array ObjectId) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damageMarkedCleared turn oids cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  exact deathtouchDealtSinceLastSba_push_other_event_eq g g' id _ hevs
    (fun h => by cases h) (fun _ h => by cases h)

/-- CR 701.69a / 704.5h: Recording `GameEvent.damageMarkedRemoved` reduces marked damage without
erasing `deathtouchDealtSinceLastSba`. -/
theorem Game.deathtouchDealtSinceLastSba_preserves_after_markedRemoved (g g' : Game)
    (id targetId : ObjectId) (turn amt : Nat) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damageMarkedRemoved turn targetId amt cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  exact deathtouchDealtSinceLastSba_push_other_event_eq g g' id _ hevs
    (fun h => by cases h) (fun _ h => by cases h)

/-- CR 701.69a / 704.5g: Once all marked damage on a creature `o` is cleared
(`o.status.damage = 0`), `o` no longer satisfies CR 704.5g's lethal-damage condition
(`o.status.damage > 0 ∧ o.status.damage ≥ toughness`). -/
theorem Game.heal_avoids_lethalDamage_704_5g (g : Game) (id : ObjectId) (i : Nat)
    (hidx : g.findObjectIdx? id = some i) (tough : Int) :
    let g' := g.applyDamageEvent (.markedCleared #[id])
    ∃ o', g'.findObject? id = some o' ∧ ¬(o'.status.damage > 0 ∧ o'.status.damage ≥ tough) := by
  intro g'
  have hfind := applyDamageEvent_markedCleared_singleton g id i hidx
  refine ⟨_, hfind, ?_⟩
  dsimp only
  omega

/-- CR 701.69a / 704.5g: Partial healing (`markedRemoved id amt`) that brings a creature's marked
damage strictly below `tough` prevents CR 704.5g lethal-damage destruction (`¬(dmg ≥ tough)`). -/
theorem Game.partial_heal_avoids_lethalDamage_704_5g (g : Game) (id : ObjectId) (amt : Nat)
    (i : Nat) (hidx : g.findObjectIdx? id = some i) (tough : Int) (htpos : 0 < tough)
    (hbelow : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.damage - (amt : Int) < tough) :
    let g' := g.applyDamageEvent (.markedRemoved id amt)
    ∃ o', g'.findObject? id = some o' ∧ ¬(o'.status.damage ≥ tough) := by
  intro g'
  have hfind := applyDamageEvent_markedRemoved_exact g id amt i hidx
  refine ⟨_, hfind, ?_⟩
  dsimp only
  split <;> omega

/-! ### 7. Concrete Non-Vacuity Witnesses -/

private def hlDummyCreature (nm : String) (p t : Int) (statics : Array StaticAbility := #[]) : CardDef :=
  { name := nm, types := #[.creature], power := some (.fixed p), toughness := some (.fixed t),
    staticAbilities := statics }

private def hlObj (id : ObjectId) (card : CardDef) (owner ctrl : PlayerId)
    (zone : Zone := .battlefield) (damage : Int := 0) (phasedOut : Bool := false)
    (counters : CounterBag := #[]) : GameObject :=
  { id := id
    printed := card
    owner := owner
    controller := if zone == .battlefield then some ctrl else none
    defaultController := if zone == .battlefield then some ctrl else none
    zone := zone
    status := { damage := damage, phasedOut := phasedOut, counters := counters } }

private def hlBaseGame (objs : Array GameObject) (evs : Array GameEvent := #[])
    (batch? : Option (BatchId × Option EventCause) := none) (startIdx? : Option Nat := none) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    objects := objs
    events := evs
    nextObjectId := objs.size + 10
    currentBatch := batch?
    openBatch := { startIdx? := startIdx? } }

private def hlWitnessBear : CardDef := hlDummyCreature "Bear" 3 3

private def hlWitnessBobBear : GameObject :=
  hlObj ⟨1⟩ hlWitnessBear ⟨1⟩ ⟨1⟩ .battlefield (damage := 2) (counters := #[(.minusOneMinusOne, 1)])

private def hlWitnessAliceBear : GameObject :=
  hlObj ⟨2⟩ hlWitnessBear ⟨0⟩ ⟨0⟩ .battlefield (damage := 2)

private def hlWitnessG0 : Game := hlBaseGame #[hlWitnessBobBear, hlWitnessAliceBear]

/-- Concrete kernel-checked witness: `applyDamageEvent` full clear, partial removal,
over-heal clamping at `0`, other-permanent preservation, and `-1 / -1` counter preservation
(CR 701.69a / 120.3d). -/
theorem Game.concrete_cr701_69a_damage_reducers_witness :
    let gClear := hlWitnessG0.applyDamageEvent (.markedCleared #[⟨1⟩])
    let gPart := hlWitnessG0.applyDamageEvent (.markedRemoved ⟨1⟩ 1)
    let gClamp := hlWitnessG0.applyDamageEvent (.markedRemoved ⟨1⟩ 5)
    (gClear.findObject? ⟨1⟩).map (·.status.damage) = some 0 ∧
    (gClear.findObject? ⟨1⟩).map (fun o => o.status.counterCount .minusOneMinusOne) = some 1 ∧
    (gClear.findObject? ⟨2⟩).map (·.status.damage) = some 2 ∧
    (gPart.findObject? ⟨1⟩).map (·.status.damage) = some 1 ∧
    (gPart.findObject? ⟨2⟩).map (·.status.damage) = some 2 ∧
    (gClamp.findObject? ⟨1⟩).map (·.status.damage) = some 0 := by
  intro gClear gPart gClamp
  have hidx1 : hlWitnessG0.findObjectIdx? ⟨1⟩ = some 0 := by
    unfold Game.findObjectIdx?
    dsimp only
    have hc : (hlWitnessG0.stateIndex.objCount == hlWitnessG0.objects.size) = false := rfl
    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Array.findIdx?_eq_some_iff_getElem.mpr ⟨by decide, rfl, fun j hj => by omega⟩
  have hidx2 : hlWitnessG0.findObjectIdx? ⟨2⟩ = some 1 := by
    unfold Game.findObjectIdx?
    dsimp only
    have hc : (hlWitnessG0.stateIndex.objCount == hlWitnessG0.objects.size) = false := rfl
    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Array.findIdx?_eq_some_iff_getElem.mpr ⟨by decide, rfl, fun j hj => by
      have : j = 0 := by omega
      subst this; intro h; cases h⟩
  have hfind2 : hlWitnessG0.findObject? ⟨2⟩ = some hlWitnessAliceBear := by
    unfold Game.findObject?; rw [hidx2]; rfl
  have hne21 : (⟨2⟩ : ObjectId) ≠ ⟨1⟩ := by decide
  have hdmg0 : (hlWitnessG0.objects[0]'(hlWitnessG0.findObjectIdx?_lt ⟨1⟩ 0 hidx1)).status.damage = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := applyDamageEvent_markedCleared_singleton hlWitnessG0 ⟨1⟩ 0 hidx1
    dsimp only [gClear]; rw [h]; rfl
  · have hc := applyDamageEvent_markedCleared_singleton hlWitnessG0 ⟨1⟩ 0 hidx1
    dsimp only [gClear]; rw [hc]; rfl
  · have h := applyDamageEvent_markedCleared_singleton_other hlWitnessG0 ⟨1⟩ ⟨2⟩ hne21
    dsimp only [gClear]; rw [h, hfind2]; rfl
  · have h := applyDamageEvent_markedRemoved_reduces_exact hlWitnessG0 ⟨1⟩ 1 0 hidx1 (by rw [hdmg0]; omega)
    simpa [gPart, hdmg0] using h
  · have h := applyDamageEvent_markedRemoved_other hlWitnessG0 ⟨1⟩ ⟨2⟩ 1 hne21
    dsimp only [gPart]; rw [h, hfind2]; rfl
  · exact applyDamageEvent_markedRemoved_clamp_zero hlWitnessG0 ⟨1⟩ 5 0 hidx1 (by rw [hdmg0]; omega)

/-- Concrete kernel-checked witness: `dealtDamageToInCurrentBatch` returns `false` outside any
open batch and `true` once a positive `DamageEvent.dealt` packet targeting `⟨1⟩` is recorded in
the active batch (CR 510.2 / 701.69a). -/
theorem Game.concrete_cr701_69a_simultaneous_batch_witness :
    let src : EventObject := { id := some ⟨2⟩, name := "Blocker A", owner := ⟨1⟩, controller := some ⟨1⟩ }
    let recEo : EventObject := { id := some ⟨1⟩, name := "Wolverine", owner := ⟨0⟩, controller := some ⟨0⟩ }
    let c := EventCause.turnBased (.assignCombatDamage false)
    let ev := GameEvent.rules 1 (.damage (.dealt #[
      { source := src, recipient := .permanent recEo, amount := 3, combat := true, excess := 0 }])) c (some ⟨7⟩)
    let gNoBatch := hlBaseGame #[] #[ev] none none
    let gInBatch := hlBaseGame #[] #[ev] (some (⟨7⟩, some c)) (some 0)
    gNoBatch.dealtDamageToInCurrentBatch ⟨1⟩ = false ∧
    gInBatch.dealtDamageToInCurrentBatch ⟨1⟩ = true ∧
    gInBatch.dealtDamageToInCurrentBatch ⟨9⟩ = false := by
  intro src recEo c ev gNoBatch gInBatch
  refine ⟨?_, ?_, ?_⟩
  · exact dealtDamageToInCurrentBatch_none gNoBatch ⟨1⟩ rfl
  · exact dealtDamageToInCurrentBatch_after_dealt_in_batch gInBatch ⟨1⟩ ⟨7⟩ (some c) 0 0
      rfl rfl (by omega) (by decide) 1 src recEo 3 true 0 c rfl (by omega) rfl
  · unfold Game.dealtDamageToInCurrentBatch
    dsimp only [gInBatch, hlBaseGame, Option.getD_some]
    rw [← Array.any_toList]
    have hex : (#[ev].extract 0 #[ev].size).toList = [ev] := rfl
    rw [hex]
    simp [ev, recEo, GameEvent.batch, GameEvent.change]
    decide

/-- Concrete kernel-checked witness: `EventCause.withOneShotController` rewrites one-shot and
replaced-one-shot controller attribution to the damaged permanent's controller `⟨1⟩` while leaving
turn-based causes unchanged (CR 701.69a). -/
theorem Game.concrete_cr701_69a_cause_attribution_witness :
    let spellCause := EventCause.oneShotEffect none (some ⟨99⟩) (some ⟨0⟩)
    let replCause := EventCause.replaced { kind := .saveFromDestroyRemoveCounters .plusOnePlusOne } spellCause
    let tbaCause := EventCause.turnBased .cleanupClear
    EventCause.withOneShotController spellCause ⟨1⟩ =
      EventCause.oneShotEffect none (some ⟨99⟩) (some ⟨1⟩) ∧
    EventCause.withOneShotController replCause ⟨1⟩ =
      EventCause.replaced { kind := .saveFromDestroyRemoveCounters .plusOnePlusOne }
        (EventCause.oneShotEffect none (some ⟨99⟩) (some ⟨1⟩)) ∧
    EventCause.withOneShotController tbaCause ⟨1⟩ = tbaCause := by
  decide

end Mtg.Engine
