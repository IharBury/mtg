import Mtg.Engine.Deck
import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.ReducersReplay

/-!
# CR 701.43 Exert Formal Proofs (`Mtg.Engine.Proofs.RulesExert`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.43** (**Exert**, subrules
**701.43a–d** in the 6 November 2026 Comprehensive Rules):

> **701.43a** To exert a permanent, you choose to have it not untap during your next untap step.
> **701.43b** A permanent can be exerted even if it's not tapped or has already been exerted in a
> turn. If you exert a permanent more than once before your next untap step, each effect causing
> it not to untap expires during the same untap step.
> **701.43c** An object that isn't on the battlefield can't be exerted.
> **701.43d** "You may exert [this creature] as it attacks" is an optional cost to attack (see
> rule 508.1g). Some objects with this static ability have a triggered ability that triggers
> "when you do" printed in the same paragraph. These abilities are linked. (See rule 607.2h.)

Covers:
1. **AST, `CostItem`, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, CR 605.1a–b & CR 903.4**:
   - `CostItem.exertSelf_costKind?`, `CostSpec.exertsSelf_iff_mem`
   - `PermanentOp.exert_applyTextChanges_empty`, `TriggerPattern.exerts_applyTextChanges_empty`
   - `AstTransform.mapPermanentOp_exert`, `AstTransform.mapTriggerPattern_exerts`
   - `AstFold.foldPermanentOp_exert_none`, `AstFold.foldPermanentOp_exert_some`,
     `AstFold.foldTriggerPattern_exerts`
   - `Instruction.couldAddMana_exert_false`, `Instruction.movesToOrFromLibrary_exert_false`,
     `Instruction.doesNothing_exert_false`, `Deck.instructionManaColors_exert_empty`
2. **Event Reducers (`applyPermanentExertRegenEvent`, `applyPermanentEvent`, `applyChange`) &
   Zone-Change Reset (CR 400.7)**:
   - `Game.applyPermanentExertRegenEvent_exerted_exact`,
     `Game.applyPermanentExertRegenEvent_exerted_idempotent_same_actor` (CR 701.43b),
     `Game.applyPermanentExertRegenEvent_exerted_preserves_other_actor` (CR 701.43a),
     `Game.applyPermanentExertRegenEvent_exerted_preserves_tapped_and_counters` (CR 701.43b),
     `Game.applyPermanentExertRegenEvent_exerted_other_object`,
     `Game.applyPermanentExertRegenEvent_exerted_missing_noop`
   - `Game.applyPermanentExertRegenEvent_exertCleared_exact`,
     `Game.applyPermanentExertRegenEvent_exertCleared_removes_all_occurrences` (CR 701.43b),
     `Game.applyPermanentExertRegenEvent_exertCleared_preserves_other_actor`,
     `Game.applyPermanentExertRegenEvent_exertCleared_phasedOut_clears` (CR 702.26d),
     `Game.applyPermanentExertRegenEvent_exertCleared_other_object`,
     `Game.applyPermanentExertRegenEvent_exertCleared_missing_noop`
   - `Game.applyPermanentEvent_exerted_preserves_indexValid`,
     `Game.applyPermanentEvent_exertCleared_preserves_indexValid`
   - `materializeMovedObject_clears_exertedUntilNextUntapOf` (CR 400.7)
3. **One-Shot Runtime Helpers (`exertPermanent`, `exertPermanents`, `execPermanent`)**:
   - `Game.exertPermanent_notOnBattlefield` (CR 701.43c / 702.26b),
     `Game.exertPermanent_departedActor` (CR 800.4a),
     `Game.exertPermanent_missing`,
     `Game.exertPermanent_cur_notOnBattlefield` (CR 701.43c),
     `Game.exertPermanent_live_records` (CR 701.43a–b, regardless of tapped or prior exert),
     `Game.exertPermanent_live_sets_exerted_inBatch`
   - `Game.exertPermanents_empty`, `Game.exertPermanents_singleton_live`,
     `Game.exertPermanents_singleton_noop`, `Game.exertPermanents_all_nonBattlefield_noop`,
     `Game.exertPermanents_departedActor_noop`, `Game.exertPermanents_ids_subset`
   - `Game.execPermanent_exert_none_empty_live`,
     `Game.execPermanent_exert_some_empty_actors`
4. **Activated & Mana Ability `Exert` Cost Contracts (CR 605.3a / 701.43a–c)**:
   - `manaAbilityCostItemModeled_exertSelf`
   - `manaAbilityCostHasUnmodeledItems_exertSelf_tap_mana_false` (*Arena of Glory* / *Oasis Ritualist*)
   - `manaAbilityCostHasUnmodeledItems_duplicate_exertSelf_true`
   - `ManaAbilityDef.isPlainTapWithCost_false_of_exertSelf`
   - `Game.manaAbilityDefUsable_false_of_exertSelf_notOnBattlefield` (CR 701.43c)
   - `Game.canPayActivationNonManaCost_false_of_exertsSelf_notOnBattlefield` (CR 701.43c)
5. **Attack-Exert & CR 701.43d / CR 607.2h Linked vs. Unlinked Trigger Matching**:
   - `Game.validateDeclaredAttackerInputs_rejects_exert_nonAttacker`,
     `Game.validateDeclaredAttackerInputs_rejects_duplicate_exert`,
     `Game.validateDeclaredAttackerInputs_rejects_cannotExert`
   - `GameEvent.exertedThisTurn_empty`, `GameEvent.exertedThisTurn_after_exerted`
   - `Game.BatchEventMask.addPermanentChange_exerted_hasExert`, `Game.patternCouldMatchMask_exerts_iff`
   - `Game.matchPermanentStatePattern_exerts_linked_declareAttackers_hit` (CR 701.43d / 607.2h),
     `Game.matchPermanentStatePattern_exerts_linked_costPayment_empty` (CR 701.43d / 607.2h),
     `Game.matchPermanentStatePattern_exerts_linked_oneShot_empty` (CR 701.43d / 607.2h),
     `Game.matchPermanentStatePattern_exerts_unlinked_anyCause_hit` (CR 701.43a–b),
     `Game.matchPermanentStatePattern_exerts_phasedOut_empty` (CR 702.26b),
     `Game.matchPermanentStatePattern_exerts_actor_mismatch_empty`,
     `Game.matchPermanentStatePattern_exerts_pred_mismatch_empty`
6. **Concrete Non-Vacuity Witnesses**:
   - `Game.concrete_cr701_43_untapped_and_idempotent_witness`,
     `Game.concrete_cr701_43_phasedOut_guard_and_clear_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdEx : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a with | mk r1 =>
    cases b with | mk r2 =>
    have h' : (r1 == r2) = true := h
    exact congrArg ObjectId.mk (eq_of_beq h')
  rfl {a} := by cases a with | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdEx : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a with | mk i1 =>
    cases b with | mk i2 =>
    have h' : (i1 == i2) = true := h
    exact congrArg PlayerId.mk (eq_of_beq h')
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

/-! ### 1. AST, `CostItem`, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, CR 605.1a–b & CR 903.4 -/

private theorem shortCircuitExprFold_preserves_eq_ex :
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

/-- CR 701.43a: `CostItem.exertSelf` classifies as `CostKind.exert`. -/
theorem CostItem.exertSelf_costKind? : CostItem.exertSelf.costKind? = some .exert := rfl

/-- CR 701.43a: `CostSpec.exertsSelf` holds iff `CostItem.exertSelf` appears in `c.items`. -/
theorem CostSpec.exertsSelf_iff_mem (c : CostSpec) :
    c.exertsSelf = true ↔ CostItem.exertSelf ∈ c.items := by
  unfold CostSpec.exertsSelf
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hmatch⟩
    have hEq : c.items[i]'hi = .exertSelf := by
      cases h : c.items[i]'hi <;> simp [h] at hmatch
      rfl
    rw [← hEq]
    exact Array.getElem_mem hi
  · intro hmem
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hEq⟩
    exact ⟨i, hi, by simp [hEq]⟩

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `PermanentOp.exert` identical. -/
theorem PermanentOp.exert_applyTextChanges_empty
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    HasTextChange.applyTextChanges #[] (PermanentOp.exert objs actor?) =
      PermanentOp.exert objs actor? := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text changes leave `TriggerPattern.exerts` identical. -/
theorem TriggerPattern.exerts_applyTextChanges_empty
    (subj : ObjectPred) (who : PlayerFilter) (atk : Bool) :
    HasTextChange.applyTextChanges #[] (TriggerPattern.exerts subj who atk) =
      TriggerPattern.exerts subj who atk := rfl

/-- `AstTransform.mapPermanentOp` maps both `objs` and `actor?` functorially on `.exert`. -/
theorem AstTransform.mapPermanentOp_exert (tr : AstTransform)
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    tr.mapPermanentOp (.exert objs actor?) =
      .exert (tr.expr.mapObjectExpr objs) (actor?.map tr.expr.mapPlayerExpr) := rfl

/-- `AstTransform.mapTriggerPattern` maps `subj` and `who` while preserving `asItAttacksOnly`. -/
theorem AstTransform.mapTriggerPattern_exerts (tr : AstTransform)
    (subj : ObjectPred) (who : PlayerFilter) (atk : Bool) :
    tr.mapTriggerPattern (.exerts subj who atk) =
      .exerts (tr.expr.mapObjectPred subj) (tr.expr.mapPlayerFilter who) atk := rfl

/-- `AstFold.foldPermanentOp` on `.exert objs none` folds solely `objs`. -/
theorem AstFold.foldPermanentOp_exert_none {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) :
    f.foldPermanentOp acc (.exert objs none) = f.expr.foldObjectExpr acc objs := by
  simp [AstFold.foldPermanentOp, AstFold.foldOption, ExprFold.foldOption]

/-- `AstFold.foldPermanentOp` on `.exert objs (some who)` folds `objs` then `who`
(honoring short-circuiting). -/
theorem AstFold.foldPermanentOp_exert_some {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (who : PlayerExpr) :
    f.foldPermanentOp acc (.exert objs (some who)) =
      let acc1 := f.expr.foldObjectExpr acc objs
      if f.expr.shortCircuit acc1 then acc1 else f.expr.foldPlayerExpr acc1 who := by
  simp [AstFold.foldPermanentOp, AstFold.foldOption, ExprFold.foldOption]

/-- `AstFold.foldTriggerPattern` on `.exerts subj who atk` folds `subj` then `who`. -/
theorem AstFold.foldTriggerPattern_exerts {α : Type} (f : AstFold α) (acc : α)
    (subj : ObjectPred) (who : PlayerFilter) (atk : Bool) :
    f.foldTriggerPattern acc (.exerts subj who atk) =
      f.expr.foldPlayerFilter (f.expr.foldObjectPred acc subj) who := rfl

/-- CR 605.1a–b: A one-shot Exert instruction cannot add mana. -/
theorem Instruction.couldAddMana_exert_false
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    Instruction.couldAddMana (.permanent (.exert objs actor?)) = false := by
  have ho : ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = false :=
    (ExprFold.foldObjectExpr_rel shortCircuitExprFold_preserves_eq_ex false objs).symm
  unfold Instruction.couldAddMana
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.couldAddManaFold, AstFold.foldPermanentOp, AstFold.foldOption,
    ExprFold.foldOption]
  cases actor? with
  | none => exact ho
  | some w =>
    have hw : ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false w = false :=
      (ExprFold.foldPlayerExpr_rel shortCircuitExprFold_preserves_eq_ex false w).symm
    change (if ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = true
            then ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs
            else ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr
              (({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs) w) = false
    rw [ho]
    exact hw

/-- CR 605.1a: A one-shot Exert instruction never moves cards to or from a library. -/
theorem Instruction.movesToOrFromLibrary_exert_false
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    Instruction.movesToOrFromLibrary (.permanent (.exert objs actor?)) = false := by
  have ho : ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = false :=
    (ExprFold.foldObjectExpr_rel shortCircuitExprFold_preserves_eq_ex false objs).symm
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPermanentOp, AstFold.foldOption,
    ExprFold.foldOption]
  cases actor? with
  | none => exact ho
  | some w =>
    have hw : ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false w = false :=
      (ExprFold.foldPlayerExpr_rel shortCircuitExprFold_preserves_eq_ex false w).symm
    change (if ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs = true
            then ({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs
            else ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr
              (({ shortCircuit := id } : ExprFold Bool).foldObjectExpr false objs) w) = false
    rw [ho]
    exact hw

/-- `PermanentOp.exert` is a substantive rules action (`doesNothing = false`). -/
theorem Instruction.doesNothing_exert_false
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    Instruction.doesNothing (.permanent (.exert objs actor?)) = false := by
  simp [Instruction.doesNothing]

/-- CR 903.4: A one-shot Exert instruction carries no mana symbols and contributes no colors
to Commander color identity. -/
theorem Deck.instructionManaColors_exert_empty
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    instructionManaColors.foldInstruction ColorSet.empty
      (.permanent (.exert objs actor?)) = ColorSet.empty := by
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
  cases actor? with
  | none => exact ho
  | some w =>
    have hw : ({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty w = ColorSet.empty :=
      (ExprFold.foldPlayerExpr_rel hexpr ColorSet.empty w).symm
    change (if ({} : ExprFold ColorSet).shortCircuit
                (({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs) = true
            then ({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs
            else ({} : ExprFold ColorSet).foldPlayerExpr
              (({} : ExprFold ColorSet).foldObjectExpr ColorSet.empty objs) w) = ColorSet.empty
    rw [ho]
    exact hw

/-! ### 2. Event Reducers (`applyPermanentExertRegenEvent`, `applyPermanentEvent`, `applyChange`) & CR 400.7 -/

private theorem setObjectAt_findObjectIdx?_ex (g : Game) (i : Nat) (o' : GameObject)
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

private theorem findObject?_setObjectAt_self_ex (g : Game) (i : Nat) (o' : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o'.id) (hzone : g.objects[i].zone = o'.zone)
    (hidx : g.findObjectIdx? o'.id = some i) :
    (g.setObjectAt i o' hi hid hzone).findObject? o'.id = some o' := by
  have h1 : (g.setObjectAt i o' hi hid hzone).findObjectIdx? o'.id = some i := by
    rw [setObjectAt_findObjectIdx?_ex]; exact hidx
  unfold Game.findObject?
  rw [h1]
  exact Array.getElem?_set_self (by omega)

private theorem findObject?_setObjectAt_other_ex (g : Game) (i : Nat) (o' : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o'.id) (hzone : g.objects[i].zone = o'.zone)
    (otherId : ObjectId) (hne : otherId ≠ g.objects[i].id) :
    (g.setObjectAt i o' hi hid hzone).findObject? otherId = g.findObject? otherId := by
  unfold Game.findObject?
  rw [setObjectAt_findObjectIdx?_ex]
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

private theorem pushEvent_findObjectIdx?_ex (g : Game) (e : GameEvent) (q : ObjectId) :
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

private theorem pushEvent_findObject?_ex (g : Game) (e : GameEvent) (q : ObjectId) :
    (g.pushEvent e).findObject? q = g.findObject? q := by
  unfold Game.findObject?
  rw [pushEvent_findObjectIdx?_ex]
  rfl

private theorem logMsg_findObject?_ex (g : Game) (msg : String) (q : ObjectId) :
    (g.logMsg msg).findObject? q = g.findObject? q := by
  simp only [Game.logMsg, Game.change, Game.applyEngineEvent, GameEvent.change,
    Game.applyChange, Game.applyEngineChange]
  exact pushEvent_findObject?_ex g (GameEvent.engine g.turnNumber (.logMsg msg)) q

/-- CR 701.43a–b: Applying `PermanentEvent.exerted eo actor` to a live object `id` updates only
`status.exertedUntilNextUntapOf` (adding `actor` if absent, deduplicating if present) while
preserving `tapped`, counters, zone, controller, and all other fields. -/
theorem Game.applyPermanentExertRegenEvent_exerted_exact (g : Game) (eo : EventObject)
    (id : ObjectId) (actor : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    let ex :=
      if o.status.exertedUntilNextUntapOf.contains actor then o.status.exertedUntilNextUntapOf
      else o.status.exertedUntilNextUntapOf.push actor
    (g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? id =
      some { o with status := { o.status with exertedUntilNextUntapOf := ex } } := by
  intro hi o ex
  have hid : o.id = id := g.findObjectIdx?_get_id id i hidx
  have hfe : findEventObjectIdx? g eo.id = some i := by simp [findEventObjectIdx?, heo, hidx]
  have hstep : g.applyPermanentExertRegenEvent (.exerted eo actor) =
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } } hi rfl rfl := by
    unfold applyPermanentExertRegenEvent
    dsimp only
    split
    · rename_i j hj
      have : j = i := by rw [hfe] at hj; cases hj; rfl
      subst this; rfl
    · rename_i hnone
      rw [hfe] at hnone; cases hnone
  rw [hstep]
  have hidx' : g.findObjectIdx? o.id = some i := by rw [hid]; exact hidx
  simpa [hid] using findObject?_setObjectAt_self_ex g i
    { o with status := { o.status with exertedUntilNextUntapOf := ex } } hi rfl rfl hidx'

/-- CR 701.43a–b: After `PermanentEvent.exerted eo actor`, `actor` is always present in
`status.exertedUntilNextUntapOf`. -/
theorem Game.applyPermanentExertRegenEvent_exerted_contains_actor (g : Game) (eo : EventObject)
    (id : ObjectId) (actor : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    ((g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? id).any
      (fun o => o.status.exertedUntilNextUntapOf.contains actor) = true := by
  rw [applyPermanentExertRegenEvent_exerted_exact g eo id actor i heo hidx]
  dsimp only [Option.any_some]
  split
  · assumption
  · simp

/-- CR 701.43b: Exerting a permanent a second time as the same `actor` before `actor`'s next
untap step does not duplicate `actor` in `exertedUntilNextUntapOf` (so all exertions by `actor`
expire together during that same untap step). -/
theorem Game.applyPermanentExertRegenEvent_exerted_idempotent_same_actor (g : Game)
    (eo : EventObject) (id : ObjectId) (actor : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    let g1 := g.applyPermanentExertRegenEvent (.exerted eo actor)
    (g1.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? id = g1.findObject? id := by
  intro g1
  have hhi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
  have hfe : findEventObjectIdx? g eo.id = some i := by simp [findEventObjectIdx?, heo, hidx]
  have hstep1 : g1 = g.setObjectAt i
      { g.objects[i] with
        status := { g.objects[i].status with
          exertedUntilNextUntapOf :=
            if g.objects[i].status.exertedUntilNextUntapOf.contains actor
            then g.objects[i].status.exertedUntilNextUntapOf
            else g.objects[i].status.exertedUntilNextUntapOf.push actor } } hhi rfl rfl := by
    change g.applyPermanentExertRegenEvent (.exerted eo actor) = _
    unfold applyPermanentExertRegenEvent
    dsimp only
    split
    · rename_i j hj
      have : j = i := by rw [hfe] at hj; cases hj; rfl
      subst this; rfl
    · rename_i hnone
      rw [hfe] at hnone; cases hnone
  have hidx1 : g1.findObjectIdx? id = some i := by
    rw [hstep1, setObjectAt_findObjectIdx?_ex]; exact hidx
  have hhi1 : i < g1.objects.size := g1.findObjectIdx?_lt id i hidx1
  have hobj1 : g1.objects[i]'hhi1 =
      { g.objects[i] with
        status := { g.objects[i].status with
          exertedUntilNextUntapOf :=
            if g.objects[i].status.exertedUntilNextUntapOf.contains actor
            then g.objects[i].status.exertedUntilNextUntapOf
            else g.objects[i].status.exertedUntilNextUntapOf.push actor } } := by
    simp [hstep1, Game.setObjectAt]
  have hcont1 : (g1.objects[i]'hhi1).status.exertedUntilNextUntapOf.contains actor = true := by
    rw [hobj1]; dsimp only
    split
    · assumption
    · simp
  rw [applyPermanentExertRegenEvent_exerted_exact g1 eo id actor i heo hidx1]
  rw [applyPermanentExertRegenEvent_exerted_exact g eo id actor i heo hidx]
  dsimp only
  rw [hcont1]
  simp only [↓reduceIte, hobj1]

/-- CR 701.43a: Exerting a permanent as `actor` preserves every other player `other` already in
`exertedUntilNextUntapOf` (e.g. after control changes). -/
theorem Game.applyPermanentExertRegenEvent_exerted_preserves_other_actor (g : Game)
    (eo : EventObject) (id : ObjectId) (actor other : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i)
    (hother : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.exertedUntilNextUntapOf.contains other = true) :
    ((g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? id).any
      (fun o => o.status.exertedUntilNextUntapOf.contains other) = true := by
  rw [applyPermanentExertRegenEvent_exerted_exact g eo id actor i heo hidx]
  dsimp only [Option.any_some]
  split
  · exact hother
  · simp only [Array.contains_iff_mem, Array.mem_push]
    exact Or.inl (Array.mem_of_contains_eq_true hother)

/-- CR 701.43b: Exerting a permanent never alters `status.tapped` or `status.counters`
(an untapped permanent remains untapped; counters remain intact). -/
theorem Game.applyPermanentExertRegenEvent_exerted_preserves_tapped_and_counters (g : Game)
    (eo : EventObject) (id : ObjectId) (actor : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    ((g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? id).map
        (fun o => (o.status.tapped, o.status.counters)) =
      some (g.objects[i].status.tapped, g.objects[i].status.counters) := by
  intro hi
  rw [applyPermanentExertRegenEvent_exerted_exact g eo id actor i heo hidx]
  rfl

/-- CR 701.43a: `PermanentEvent.exerted` leaves every other object `otherId ≠ id` unchanged. -/
theorem Game.applyPermanentExertRegenEvent_exerted_other_object (g : Game) (eo : EventObject)
    (id otherId : ObjectId) (actor : PlayerId)
    (heo : eo.id = some id) (hne : otherId ≠ id) :
    (g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? otherId =
      g.findObject? otherId := by
  unfold applyPermanentExertRegenEvent
  dsimp only
  split
  · rename_i i hfe
    have hidx : g.findObjectIdx? id = some i := by simpa [findEventObjectIdx?, heo] using hfe
    have hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    have hid : g.objects[i].id = id := g.findObjectIdx?_get_id id i hidx
    exact findObject?_setObjectAt_other_ex g i
      { g.objects[i] with
        status := { g.objects[i].status with
          exertedUntilNextUntapOf :=
            if g.objects[i].status.exertedUntilNextUntapOf.contains actor
            then g.objects[i].status.exertedUntilNextUntapOf
            else g.objects[i].status.exertedUntilNextUntapOf.push actor } }
      hi rfl rfl otherId (by rw [hid]; exact hne)
  · rfl

/-- Applying `PermanentEvent.exerted` when the target object is missing is an exact no-op. -/
theorem Game.applyPermanentExertRegenEvent_exerted_missing_noop (g : Game) (eo : EventObject)
    (actor : PlayerId) (hmiss : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentExertRegenEvent (.exerted eo actor) = g := by
  unfold applyPermanentExertRegenEvent
  dsimp only
  split
  · rename_i i h
    rw [hmiss] at h; cases h
  · rfl

/-- CR 701.43a–b: Applying `PermanentEvent.exertCleared eo player` filters `player` out of
`status.exertedUntilNextUntapOf` while preserving every other field on the object. -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_exact (g : Game) (eo : EventObject)
    (id : ObjectId) (player : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    let hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    let o := g.objects[i]
    (g.applyPermanentExertRegenEvent (.exertCleared eo player)).findObject? id =
      some { o with status := { o.status with
        exertedUntilNextUntapOf := o.status.exertedUntilNextUntapOf.filter (· != player) } } := by
  intro hi o
  have hid : o.id = id := g.findObjectIdx?_get_id id i hidx
  have hfe : findEventObjectIdx? g eo.id = some i := by simp [findEventObjectIdx?, heo, hidx]
  have hstep : g.applyPermanentExertRegenEvent (.exertCleared eo player) =
      g.setObjectAt i { o with status := { o.status with
        exertedUntilNextUntapOf := o.status.exertedUntilNextUntapOf.filter (· != player) } }
        hi rfl rfl := by
    unfold applyPermanentExertRegenEvent
    dsimp only
    split
    · rename_i j hj
      have : j = i := by rw [hfe] at hj; cases hj; rfl
      subst this; rfl
    · rename_i hnone
      rw [hfe] at hnone; cases hnone
  rw [hstep]
  have hidx' : g.findObjectIdx? o.id = some i := by rw [hid]; exact hidx
  simpa [hid] using findObject?_setObjectAt_self_ex g i
    { o with status := { o.status with
      exertedUntilNextUntapOf := o.status.exertedUntilNextUntapOf.filter (· != player) } }
    hi rfl rfl hidx'

/-- CR 701.43a–b: After `PermanentEvent.exertCleared eo player`, `player` is no longer in
`status.exertedUntilNextUntapOf` (clearing all exertions for `player` in that single untap step). -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_removes_all_occurrences (g : Game)
    (eo : EventObject) (id : ObjectId) (player : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) :
    ((g.applyPermanentExertRegenEvent (.exertCleared eo player)).findObject? id).any
      (fun o => o.status.exertedUntilNextUntapOf.contains player) = false := by
  rw [applyPermanentExertRegenEvent_exertCleared_exact g eo id player i heo hidx]
  dsimp only [Option.any_some]
  cases h : ((g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.exertedUntilNextUntapOf.filter
      (· != player)).contains player with
  | false => rfl
  | true =>
    exfalso
    have hmem : player ∈ (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.exertedUntilNextUntapOf.filter
        (· != player) := Array.mem_of_contains_eq_true h
    rw [Array.mem_filter] at hmem
    simp at hmem

/-- CR 701.43a: Clearing `player`'s exert effect preserves any distinct `other ≠ player`'s exert
effect on the same permanent. -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_preserves_other_actor (g : Game)
    (eo : EventObject) (id : ObjectId) (player other : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i) (hne : other ≠ player)
    (hother : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.exertedUntilNextUntapOf.contains other = true) :
    ((g.applyPermanentExertRegenEvent (.exertCleared eo player)).findObject? id).any
      (fun o => o.status.exertedUntilNextUntapOf.contains other) = true := by
  rw [applyPermanentExertRegenEvent_exertCleared_exact g eo id player i heo hidx]
  dsimp only [Option.any_some]
  apply Array.contains_iff_mem.mpr
  rw [Array.mem_filter]
  exact ⟨Array.mem_of_contains_eq_true hother, by simp [hne]⟩

/-- CR 701.43a / 702.26d: `PermanentEvent.exertCleared` clears `player` even when the permanent is
currently phased out (`phasedOut = true`), while keeping it phased out. -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_phasedOut_clears (g : Game)
    (eo : EventObject) (id : ObjectId) (player : PlayerId) (i : Nat)
    (heo : eo.id = some id) (hidx : g.findObjectIdx? id = some i)
    (hph : (g.objects[i]'(g.findObjectIdx?_lt id i hidx)).status.phasedOut = true) :
    ((g.applyPermanentExertRegenEvent (.exertCleared eo player)).findObject? id).any
      (fun o => o.status.phasedOut && !o.status.exertedUntilNextUntapOf.contains player) = true := by
  rw [applyPermanentExertRegenEvent_exertCleared_exact g eo id player i heo hidx]
  dsimp only [Option.any_some]
  simp [hph]

/-- CR 701.43a: `PermanentEvent.exertCleared` leaves every other object `otherId ≠ id` unchanged. -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_other_object (g : Game) (eo : EventObject)
    (id otherId : ObjectId) (player : PlayerId)
    (heo : eo.id = some id) (hne : otherId ≠ id) :
    (g.applyPermanentExertRegenEvent (.exertCleared eo player)).findObject? otherId =
      g.findObject? otherId := by
  unfold applyPermanentExertRegenEvent
  dsimp only
  split
  · rename_i i hfe
    have hidx : g.findObjectIdx? id = some i := by simpa [findEventObjectIdx?, heo] using hfe
    have hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    have hid : g.objects[i].id = id := g.findObjectIdx?_get_id id i hidx
    exact findObject?_setObjectAt_other_ex g i
      { g.objects[i] with
        status := { g.objects[i].status with
          exertedUntilNextUntapOf := g.objects[i].status.exertedUntilNextUntapOf.filter (· != player) } }
      hi rfl rfl otherId (by rw [hid]; exact hne)
  · rfl

/-- Applying `PermanentEvent.exertCleared` when the target object is missing is an exact no-op. -/
theorem Game.applyPermanentExertRegenEvent_exertCleared_missing_noop (g : Game) (eo : EventObject)
    (player : PlayerId) (hmiss : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentExertRegenEvent (.exertCleared eo player) = g := by
  unfold applyPermanentExertRegenEvent
  dsimp only
  split
  · rename_i i h
    rw [hmiss] at h; cases h
  · rfl

/-- `PermanentEvent.exerted` preserves full `StateIndex.Valid`. -/
theorem Game.applyPermanentEvent_exerted_preserves_indexValid {g : Game}
    (eo : EventObject) (actor : PlayerId)
    (hval : g.stateIndex.Valid g.objects g.events)
    (hdist : DistinctObjectIds g.objects) :
    (g.applyPermanentEvent (.exerted eo actor)).stateIndex.Valid
      (g.applyPermanentEvent (.exerted eo actor)).objects
      (g.applyPermanentEvent (.exerted eo actor)).events :=
  applyPermanentEvent_preserves_indexValid (.exerted eo actor) none hval hdist

/-- `PermanentEvent.exertCleared` preserves full `StateIndex.Valid`. -/
theorem Game.applyPermanentEvent_exertCleared_preserves_indexValid {g : Game}
    (eo : EventObject) (player : PlayerId)
    (hval : g.stateIndex.Valid g.objects g.events)
    (hdist : DistinctObjectIds g.objects) :
    (g.applyPermanentEvent (.exertCleared eo player)).stateIndex.Valid
      (g.applyPermanentEvent (.exertCleared eo player)).objects
      (g.applyPermanentEvent (.exertCleared eo player)).events :=
  applyPermanentEvent_preserves_indexValid (.exertCleared eo player) none hval hdist

/-- CR 400.7 / 701.43a: Moving an object to any zone creates a new object with
`status.exertedUntilNextUntapOf = #[]` (prior exert effects do not follow across zone changes). -/
theorem Game.materializeMovedObject_clears_exertedUntilNextUntapOf
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat) (printed : CardDef)
    (existing? : Option GameObject) :
    (Game.materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.exertedUntilNextUntapOf =
      #[] := by
  unfold Game.materializeMovedObject
  dsimp only
  generalize
    (if (after.counters == entersWith ||
        after.counters == (Status.withCounterBag {} entersWith).toCounterBag) = true then
      after.counters
    else after.counters.merge entersWith) = mc
  cases hne : mc.isEmpty <;>
    simp only [↓reduceIte, Bool.false_eq_true, Status.withCounterBag] <;>
    (by_cases h1 : (toZone.toOwnerZone after.owner == .battlefield) = true
     · simp [h1]
     · by_cases h2 : (toZone.toOwnerZone after.owner == .stack) = true
       · simp [h1, h2]
       · by_cases h3 : (toZone.toOwnerZone after.owner == .exile) = true <;> simp [h1, h2, h3])

/-! ### 3. One-Shot Runtime Helpers (`exertPermanent`, `exertPermanents`, `execPermanent`) -/

/-- CR 701.43c / 702.26b: An object not phased in on the battlefield (any non-battlefield zone
or a phased-out permanent) cannot be exerted — exact no-op returning `(g, false)`. -/
theorem Game.exertPermanent_notOnBattlefield (g : Game) (o : GameObject)
    (actor : PlayerId) (cause : EventCause) (hnot : o.isOnBattlefield = false) :
    g.exertPermanent o actor cause = (g, false) := by
  simp [exertPermanent, hnot]

/-- CR 800.4a / 701.43a: A player who has left the game cannot exert a permanent — exact no-op
returning `(g, false)`. -/
theorem Game.exertPermanent_departedActor (g : Game) (o : GameObject)
    (actor : PlayerId) (cause : EventCause) (hdep : g.stillInGame actor = false) :
    g.exertPermanent o actor cause = (g, false) := by
  simp [exertPermanent, hdep]

/-- Exerting a missing object is an exact no-op returning `(g, false)`. -/
theorem Game.exertPermanent_missing (g : Game) (o : GameObject)
    (actor : PlayerId) (cause : EventCause) (hmiss : g.findObject? o.id = none) :
    g.exertPermanent o actor cause = (g, false) := by
  unfold exertPermanent
  split
  · rfl
  · simp [hmiss]

/-- CR 701.43c / 702.26b: If the live object at `o.id` is no longer phased in on the battlefield,
`exertPermanent` is an exact no-op returning `(g, false)`. -/
theorem Game.exertPermanent_cur_notOnBattlefield (g : Game) (o cur : GameObject)
    (actor : PlayerId) (cause : EventCause)
    (hfind : g.findObject? o.id = some cur) (hcur : cur.isOnBattlefield = false) :
    g.exertPermanent o actor cause = (g, false) := by
  unfold exertPermanent
  split
  · rfl
  · simp [hfind, hcur]

/-- CR 701.43a–b: Exerting a live phased-in battlefield permanent as a living `actor` records
`GameEvent.exerted` and returns `true` regardless of whether the permanent is tapped, untapped,
or already exerted. -/
theorem Game.exertPermanent_live_records (g : Game) (o cur : GameObject)
    (actor : PlayerId) (cause : EventCause)
    (hoBf : o.isOnBattlefield = true) (hstill : g.stillInGame actor = true)
    (hfind : g.findObject? o.id = some cur) (hcurBf : cur.isOnBattlefield = true) :
    let g1 := g.record (GameEvent.exerted g.turnNumber (g.snapshot cur) actor (cause := cause))
    g.exertPermanent o actor cause =
      (g1.logMsg s!"{g.playerName actor} exerts {g.name cur}", true) := by
  simp [exertPermanent, hoBf, hstill, hfind, hcurBf]

private theorem applyPermanentExert_congr_findObject?_ex (g1 g2 : Game)
    (eo : EventObject) (actor : PlayerId) (q : ObjectId)
    (hobjs : g1.objects = g2.objects)
    (hidx : ∀ z, g1.findObjectIdx? z = g2.findObjectIdx? z) :
    (g1.applyPermanentEvent (.exerted eo actor) none).findObject? q =
      (g2.applyPermanentEvent (.exerted eo actor) none).findObject? q := by
  change (g1.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? q =
    (g2.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? q
  cases heo : eo.id with
  | none =>
    have hm1 : Game.findEventObjectIdx? g1 eo.id = none := by simp [Game.findEventObjectIdx?, heo]
    have hm2 : Game.findEventObjectIdx? g2 eo.id = none := by simp [Game.findEventObjectIdx?, heo]
    rw [Game.applyPermanentExertRegenEvent_exerted_missing_noop g1 eo actor hm1,
      Game.applyPermanentExertRegenEvent_exerted_missing_noop g2 eo actor hm2]
    unfold Game.findObject?; rw [hidx q, hobjs]
  | some id =>
    by_cases hq : q = id
    · subst hq
      cases h1 : g1.findObjectIdx? q with
      | none =>
        have h2 : g2.findObjectIdx? q = none := by rw [← hidx q, h1]
        have hm1 : Game.findEventObjectIdx? g1 eo.id = none := by simp [Game.findEventObjectIdx?, heo, h1]
        have hm2 : Game.findEventObjectIdx? g2 eo.id = none := by simp [Game.findEventObjectIdx?, heo, h2]
        rw [Game.applyPermanentExertRegenEvent_exerted_missing_noop g1 eo actor hm1,
          Game.applyPermanentExertRegenEvent_exerted_missing_noop g2 eo actor hm2]
        unfold Game.findObject?; rw [hidx q, hobjs]
      | some i =>
        have h2 : g2.findObjectIdx? q = some i := by rw [← hidx q, h1]
        rw [Game.applyPermanentExertRegenEvent_exerted_exact g1 eo q actor i heo h1,
          Game.applyPermanentExertRegenEvent_exerted_exact g2 eo q actor i heo h2]
        have hlt1 : i < g1.objects.size := g1.findObjectIdx?_lt q i h1
        have hlt2 : i < g2.objects.size := g2.findObjectIdx?_lt q i h2
        have hget : g1.objects[i]'hlt1 = g2.objects[i]'hlt2 := by
          have heq : some (g1.objects[i]'hlt1) = some (g2.objects[i]'hlt2) := by
            simpa [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2] using
              congrArg (fun arr => arr[i]?) hobjs
          exact Option.some.inj heq
        simp only [hget]
    · rw [Game.applyPermanentExertRegenEvent_exerted_other_object g1 eo id q actor heo hq,
        Game.applyPermanentExertRegenEvent_exerted_other_object g2 eo id q actor heo hq]
      unfold Game.findObject?; rw [hidx q, hobjs]

private theorem record_exerted_inBatch_findObject?_ex (g : Game) (bid : BatchId)
    (bc : Option EventCause) (turn : Nat) (eo : EventObject) (actor : PlayerId) (c : EventCause)
    (hbatch : g.currentBatch = some (bid, bc)) (q : ObjectId) :
    (g.record (GameEvent.rules turn (.permanent (.exerted eo actor)) c)).findObject? q =
      (g.applyPermanentExertRegenEvent (.exerted eo actor)).findObject? q := by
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
    exact applyPermanentExert_congr_findObject?_ex _ g eo actor q rfl
      (fun z => pushEvent_findObjectIdx?_ex g (.rules turn (.permanent (.exerted eo actor)) cause' (some bid)) z)
  | some actualId =>
    exact applyPermanentExert_congr_findObject?_ex _ g eo actor q rfl
      (fun z => pushEvent_findObjectIdx?_ex g (.rules turn (.permanent (.exerted eo actor)) cause' (some bid)) z)

/-- Inside an open batch, `exertPermanent` updates the live permanent's
`status.exertedUntilNextUntapOf` to include `actor` while preserving `tapped` and `counters`. -/
theorem Game.exertPermanent_live_sets_exerted_inBatch (g : Game) (o cur : GameObject)
    (actor : PlayerId) (cause : EventCause) (bid : BatchId) (bc : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc))
    (hoBf : o.isOnBattlefield = true) (hstill : g.stillInGame actor = true)
    (i : Nat) (hidx : g.findObjectIdx? o.id = some i)
    (hcurEq : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = cur)
    (hcurBf : cur.isOnBattlefield = true) :
    ((g.exertPermanent o actor cause).1.findObject? o.id).map
      (fun x => (x.status.exertedUntilNextUntapOf.contains actor, x.status.tapped, x.status.counters)) =
      some (true, cur.status.tapped, cur.status.counters) := by
  have hfind : g.findObject? o.id = some cur := by
    unfold Game.findObject?
    rw [hidx]
    simp [Array.getElem?_eq_getElem (g.findObjectIdx?_lt o.id i hidx), hcurEq]
  have hid : cur.id = o.id := by
    rw [← hcurEq]
    exact g.findObjectIdx?_get_id o.id i hidx
  have hsnapId : (g.snapshot cur).id = some o.id := by
    unfold Game.snapshot
    dsimp only
    rw [hid]
  rw [exertPermanent_live_records g o cur actor cause hoBf hstill hfind hcurBf]
  dsimp only
  rw [logMsg_findObject?_ex]
  unfold GameEvent.exerted
  rw [record_exerted_inBatch_findObject?_ex g bid bc g.turnNumber (g.snapshot cur) actor cause hbatch o.id]
  rw [applyPermanentExertRegenEvent_exerted_exact g (g.snapshot cur) o.id actor i hsnapId hidx]
  dsimp only [Option.map_some]
  rw [hcurEq]
  split
  · rename_i hc; simp only [hc]
  · simp

/-- Exerting an empty array of objects is an exact no-op. -/
theorem Game.exertPermanents_empty (g : Game) (actor : PlayerId) (cause : EventCause) :
    g.exertPermanents #[] actor cause = (g, #[]) := rfl

/-- Exerting a singleton live permanent records `o.id` in the exerted-IDs array. -/
theorem Game.exertPermanents_singleton_live (g : Game) (o cur : GameObject)
    (actor : PlayerId) (cause : EventCause)
    (hoBf : o.isOnBattlefield = true) (hstill : g.stillInGame actor = true)
    (hfind : g.findObject? o.id = some cur) (hcurBf : cur.isOnBattlefield = true) :
    g.exertPermanents #[o] actor cause =
      ((g.exertPermanent o actor cause).1, #[o.id]) := by
  have hrec := exertPermanent_live_records g o cur actor cause hoBf hstill hfind hcurBf
  unfold exertPermanents
  rw [← Array.foldl_toList]
  simp [hrec]

/-- Exerting a singleton object that cannot be exerted returns `(g, #[])`. -/
theorem Game.exertPermanents_singleton_noop (g : Game) (o : GameObject)
    (actor : PlayerId) (cause : EventCause)
    (hnoop : g.exertPermanent o actor cause = (g, false)) :
    g.exertPermanents #[o] actor cause = (g, #[]) := by
  unfold exertPermanents
  rw [← Array.foldl_toList]
  simp [hnoop]

/-- CR 701.43c: If every object in `objs` is off the battlefield (or phased out),
`exertPermanents` is an exact no-op returning `(g, #[])`. -/
theorem Game.exertPermanents_all_nonBattlefield_noop (g : Game) (objs : Array GameObject)
    (actor : PlayerId) (cause : EventCause)
    (hall : ∀ o ∈ objs, o.isOnBattlefield = false) :
    g.exertPermanents objs actor cause = (g, #[]) := by
  unfold exertPermanents
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject) (st : Game) (ids : Array ObjectId),
      (∀ o ∈ ls, o.isOnBattlefield = false) →
      ls.foldl (fun (acc : Game × Array ObjectId) o =>
        let (gCur, ids) := acc
        let (gNext, ok) := gCur.exertPermanent o actor cause
        if ok then (gNext, ids.push o.id) else (gNext, ids)) (st, ids) = (st, ids) := by
    intro ls
    induction ls with
    | nil => intro st ids _; rfl
    | cons x xs ih =>
      intro st ids hxs
      have hx : x.isOnBattlefield = false := hxs x (List.mem_cons_self ..)
      simp only [List.foldl_cons, exertPermanent_notOnBattlefield st x actor cause hx,
        Bool.false_eq_true, ↓reduceIte]
      exact ih st ids (fun o ho => hxs o (List.mem_cons_of_mem _ ho))
  exact h objs.toList g #[] (fun o ho => hall o (Array.mem_toList_iff.mp ho))

/-- CR 800.4a: If `actor` has left the game, `exertPermanents` is an exact no-op returning
`(g, #[])` across any array of objects. -/
theorem Game.exertPermanents_departedActor_noop (g : Game) (objs : Array GameObject)
    (actor : PlayerId) (cause : EventCause) (hdep : g.stillInGame actor = false) :
    g.exertPermanents objs actor cause = (g, #[]) := by
  unfold exertPermanents
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject) (ids : Array ObjectId),
      ls.foldl (fun (acc : Game × Array ObjectId) o =>
        let (gCur, ids) := acc
        let (gNext, ok) := gCur.exertPermanent o actor cause
        if ok then (gNext, ids.push o.id) else (gNext, ids)) (g, ids) = (g, ids) := by
    intro ls
    induction ls with
    | nil => intro ids; rfl
    | cons x xs ih =>
      intro ids
      simp only [List.foldl_cons, exertPermanent_departedActor g x actor cause hdep,
        Bool.false_eq_true, ↓reduceIte]
      exact ih ids
  exact h objs.toList #[]

/-- Every ID returned by `exertPermanents` belongs to an object in `objs`. -/
theorem Game.exertPermanents_ids_subset (g : Game) (objs : Array GameObject)
    (actor : PlayerId) (cause : EventCause) :
    ∀ id ∈ (g.exertPermanents objs actor cause).2, ∃ o ∈ objs, o.id = id := by
  unfold exertPermanents
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List GameObject) (acc : Game × Array ObjectId),
      (∀ id ∈ acc.2, ∃ o ∈ objs, o.id = id) →
      (∀ o ∈ ls, o ∈ objs) →
      ∀ id ∈ (ls.foldl (fun (acc : Game × Array ObjectId) o =>
        let (gCur, ids) := acc
        let (gNext, ok) := gCur.exertPermanent o actor cause
        if ok then (gNext, ids.push o.id) else (gNext, ids)) acc).2,
        ∃ o ∈ objs, o.id = id := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons]
      apply ih
      · rcases acc with ⟨gCur, ids⟩
        dsimp only at hacc ⊢
        split
        · intro id hid
          rw [Array.mem_push] at hid
          rcases hid with hid | rfl
          · exact hacc id hid
          · exact ⟨x, hsub x (List.mem_cons_self ..), rfl⟩
        · exact hacc
      · intro o ho; exact hsub o (List.mem_cons_of_mem _ ho)
  exact h objs.toList (g, #[]) (fun _ hid => by simp at hid) (fun o ho => Array.mem_toList_iff.mp ho)

/-- CR 701.43c / 110.1 / 702.26b: Executing `PermanentOp.exert objs none` when no live phased-in
battlefield permanent matches `objs` is an exact state no-op returning `succeeded := false`. -/
theorem Game.execPermanent_exert_none_empty_live (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr)
    (hempty : (resolveLiveObjects g (interpEnv g ctx) objs).filter (·.isOnBattlefield) = #[]) :
    execPermanent g ctx (.exert objs none) =
      (g, some { objects := #[], succeeded := false }, #[]) := by
  rw [execPermanent_exert]
  simp [hempty]

/-- CR 800.4a / 701.43a: Executing `PermanentOp.exert objs (some who)` when no living player
matches `who` is an exact state no-op returning `succeeded := false`. -/
theorem Game.execPermanent_exert_some_empty_actors (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (who : PlayerExpr)
    (hempty : (EvalExpr.evalPlayer g (interpEnv g ctx) who).filter g.stillInGame = #[]) :
    execPermanent g ctx (.exert objs (some who)) =
      (g, some { objects := #[], succeeded := false }, #[]) := by
  rw [execPermanent_exert]
  simp [hempty]

/-! ### 4. Activated & Mana Ability `Exert` Cost Contracts (CR 605.3a / 701.43a–c) -/

/-- CR 605.3a / 701.43a: `CostItem.exertSelf` is modeled in `ManaAbilityDef` / `activateManaAbility`. -/
theorem Game.manaAbilityCostItemModeled_exertSelf :
    Game.manaAbilityCostItemModeled .exertSelf = true := rfl

/-- CR 605.3a / 701.43a: Mana abilities costing `{R}, {T}, Exert ~` (*Arena of Glory*) or
`{T}, Exert ~` (*Oasis Ritualist*) have no unmodeled cost items. -/
theorem Game.manaAbilityCostHasUnmodeledItems_exertSelf_tap_mana_false (mc : ManaCost) :
    Game.manaAbilityCostHasUnmodeledItems { items := #[.mana mc, .tapSelf, .exertSelf] } = false ∧
    Game.manaAbilityCostHasUnmodeledItems { items := #[.tapSelf, .exertSelf] } = false := by
  constructor
  · unfold Game.manaAbilityCostHasUnmodeledItems
    dsimp only
    rw [← Array.any_toList]
    repeat (rw [← Array.length_toList, Array.toList_filter])
    rfl
  · unfold Game.manaAbilityCostHasUnmodeledItems
    dsimp only
    rw [← Array.any_toList]
    repeat (rw [← Array.length_toList, Array.toList_filter])
    rfl

/-- Duplicate `CostItem.exertSelf` in a single mana ability cost is rejected as unmodeled. -/
theorem Game.manaAbilityCostHasUnmodeledItems_duplicate_exertSelf_true :
    Game.manaAbilityCostHasUnmodeledItems { items := #[.exertSelf, .exertSelf] } = true := by
  unfold Game.manaAbilityCostHasUnmodeledItems
  dsimp only
  rw [← Array.any_toList]
  repeat (rw [← Array.length_toList, Array.toList_filter])
  rfl

/-- CR 605.3a / 701.43a: Any mana ability whose cost includes `CostItem.exertSelf` is never
classified as a plain-`{T}` mana ability (so automatic `tap` / `ManaSolver` never exerts a
permanent without explicit activation). -/
theorem Game.ManaAbilityDef.isPlainTapWithCost_false_of_exertSelf (d : Game.ManaAbilityDef)
    (effCost : ManaCost) (hex : d.exertSelf = true) :
    d.isPlainTapWithCost effCost = false := by
  have hmem : CostItem.exertSelf ∈ d.ability.cost.items :=
    (CostSpec.exertsSelf_iff_mem d.ability.cost).mp hex
  have hall : (d.ability.cost.items.all fun
      | .tapSelf | .mana _ => true
      | _ => false) = false := by
    rw [Array.all_eq_false]
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, hEq⟩
    exact ⟨i, hi, by simp [hEq]⟩
  unfold Game.ManaAbilityDef.isPlainTapWithCost
  simp only [Bool.and_eq_false_iff]
  repeat first | right; exact hall | left

/-- CR 701.43c / 605.3a: A mana ability with `Exert` cost is unusable when its source is not
phased in on the battlefield. -/
theorem Game.manaAbilityDefUsable_false_of_exertSelf_notOnBattlefield (g : Game)
    (p : PlayerId) (o : GameObject) (d : Game.ManaAbilityDef)
    (hex : d.exertSelf = true) (hnot : o.isOnBattlefield = false) :
    g.manaAbilityDefUsable p o d = false := by
  unfold manaAbilityDefUsable
  simp [hex, hnot]

/-- CR 701.43c: A non-mana activated ability with `CostItem.exertSelf` cannot have its non-mana
cost paid when its source is not phased in on the battlefield. -/
theorem Game.canPayActivationNonManaCost_false_of_exertsSelf_notOnBattlefield (g : Game)
    (p : PlayerId) (o : GameObject) (ab : ActivatedAbility) (grantorId? : Option ObjectId)
    (hex : ab.cost.exertsSelf = true) (hnot : o.isOnBattlefield = false) :
    g.canPayActivationNonManaCost p o ab grantorId? = false := by
  unfold canPayActivationNonManaCost
  simp [hex, hnot]

/-! ### 5. Attack-Exert & CR 701.43d / CR 607.2h Linked vs. Unlinked Trigger Matching -/

/-- CR 701.43d: `validateDeclaredAttackerInputs` rejects exerting an object not in `ids`. -/
theorem Game.validateDeclaredAttackerInputs_rejects_exert_nonAttacker (g : Game)
    (exId : ObjectId) :
    (g.validateDeclaredAttackerInputs #[] #[exId]).isOk = false := by
  simp [validateDeclaredAttackerInputs, Except.isOk, Except.toBool,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-- CR 701.43d: `validateDeclaredAttackerInputs` rejects duplicate entries in `exertAttackers`. -/
theorem Game.validateDeclaredAttackerInputs_rejects_duplicate_exert (g : Game)
    (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o) (hcan : g.canExertAsItAttacks o = true) :
    (g.validateDeclaredAttackerInputs #[id] #[id, id]).isOk = false := by
  simp [validateDeclaredAttackerInputs, hfind, hcan, Except.isOk, Except.toBool,
    throw, throwThe, MonadExceptOf.throw]

/-- CR 701.43d: `validateDeclaredAttackerInputs` rejects exerting a declared attacker for which
`canExertAsItAttacks` is `false`. -/
theorem Game.validateDeclaredAttackerInputs_rejects_cannotExert (g : Game)
    (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o) (hno : g.canExertAsItAttacks o = false) :
    (g.validateDeclaredAttackerInputs #[id] #[id]).isOk = false := by
  simp [validateDeclaredAttackerInputs, hfind, hno, Except.isOk, Except.toBool,
    throw, throwThe, MonadExceptOf.throw]

/-- `GameEvent.exertedThisTurn` is `false` on an empty event log. -/
theorem GameEvent.exertedThisTurn_empty (turn : Nat) (obj : ObjectId) :
    GameEvent.exertedThisTurn #[] turn obj = false := by
  simp [GameEvent.exertedThisTurn, GameEvent.anyTurnRange]

/-- `GameEvent.exertedThisTurn` is `true` when the log contains a matching `.exerted` event on
`turn` inside `[lo, hi)`. -/
theorem GameEvent.exertedThisTurn_after_exerted (turn : Nat) (eo : EventObject)
    (obj : ObjectId) (actor : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (heo : eo.id = some obj) :
    GameEvent.exertedThisTurn #[.rules turn (.permanent (.exerted eo actor)) cause b?]
      turn obj 0 1 = true := by
  simp [GameEvent.exertedThisTurn, GameEvent.anyTurnRange, GameEvent.turn, GameEvent.change, heo]

/-- `BatchEventMask.addPermanentChange` sets `hasExert = true` on `PermanentEvent.exerted`. -/
theorem Game.BatchEventMask.addPermanentChange_exerted_hasExert (m : Game.BatchEventMask)
    (eo : EventObject) (actor : PlayerId) :
    (m.addPermanentChange (.exerted eo actor)).hasExert = true := rfl

/-- `patternCouldMatchMask` checks `m.hasExert` for any `TriggerPattern.exerts`. -/
theorem Game.patternCouldMatchMask_exerts_iff (m : Game.BatchEventMask)
    (subj : ObjectPred) (who : PlayerFilter) (atk : Bool) :
    Game.patternCouldMatchMask m (.exerts subj who atk) = m.hasExert := rfl

/-- CR 701.43d / 607.2h: A linked attack-exert trigger (`asItAttacksOnly = true`) fires when a
matching permanent is exerted as part of declaring attackers (`EventCause.turnBased .declareAttackers`). -/
theorem Game.matchPermanentStatePattern_exerts_linked_declareAttackers_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId) (b? : Option BatchId)
    (hph : eo.phasedOut = false)
    (hwho : post.matchTriggerPlayerFilter src srcCtrl who actor = true)
    (hsubj : post.evalTriggerPred src srcCtrl (Game.findTriggerEventObj post eo) subj = true) :
    (Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) (.turnBased .declareAttackers) b?]
      board src srcCtrl ab (.exerts subj who true) controlLostList).size = 1 := by
  have hc : ((EventCause.turnBased .declareAttackers).unreplaced == .turnBased .declareAttackers) = true := rfl
  simp [Game.matchPermanentStatePattern, GameEvent.change, GameEvent.cause?, hc,
    hph, hwho, hsubj]

/-- CR 701.43d / 607.2h: A linked `"You may exert [this creature] as it attacks. When you do, ..."`
trigger (`asItAttacksOnly = true`) does NOT fire when the creature is exerted to pay an activated
or mana ability cost (`EventCause.costPayment .exert ..`). -/
theorem Game.matchPermanentStatePattern_exerts_linked_costPayment_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor payer : PlayerId) (forObj? : Option ObjectId)
    (b? : Option BatchId) :
    Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) (.costPayment .exert payer forObj?) b?]
      board src srcCtrl ab (.exerts subj who true) controlLostList = #[] := by
  have hc : ((EventCause.costPayment .exert payer forObj?).unreplaced == .turnBased .declareAttackers) = false := rfl
  cases hph : eo.phasedOut <;>
    simp [Game.matchPermanentStatePattern, GameEvent.change, GameEvent.cause?, hc, hph]

/-- CR 701.43d / 607.2h: A linked `"You may exert [this creature] as it attacks. When you do, ..."`
trigger (`asItAttacksOnly = true`) does NOT fire when the creature is exerted by a one-shot spell
or ability (`EventCause.oneShotEffect ..`). -/
theorem Game.matchPermanentStatePattern_exerts_linked_oneShot_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId)
    (effId? : Option EffectId) (srcId? : Option ObjectId) (ctrl? : Option PlayerId)
    (b? : Option BatchId) :
    Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) (.oneShotEffect effId? srcId? ctrl?) b?]
      board src srcCtrl ab (.exerts subj who true) controlLostList = #[] := by
  have hc : ((EventCause.oneShotEffect effId? srcId? ctrl?).unreplaced == .turnBased .declareAttackers) = false := rfl
  cases hph : eo.phasedOut <;>
    simp [Game.matchPermanentStatePattern, GameEvent.change, GameEvent.cause?, hc, hph]

/-- CR 701.43a–b: An unlinked exert trigger (`asItAttacksOnly = false`, e.g. *Trueheart Twins* /
*Battlefield Scavenger* / *Resolute Survivors*) fires for ANY cause (attacking, activated cost,
mana ability cost, or one-shot effect) whenever `who` and `subj` match. -/
theorem Game.matchPermanentStatePattern_exerts_unlinked_anyCause_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (hph : eo.phasedOut = false)
    (hwho : post.matchTriggerPlayerFilter src srcCtrl who actor = true)
    (hsubj : post.evalTriggerPred src srcCtrl (Game.findTriggerEventObj post eo) subj = true) :
    (Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) cause b?]
      board src srcCtrl ab (.exerts subj who false) controlLostList).size = 1 := by
  simp [Game.matchPermanentStatePattern, GameEvent.change, hph, hwho, hsubj]

/-- CR 702.26b: A phased-out permanent snapshot never fires `TriggerPattern.exerts`. -/
theorem Game.matchPermanentStatePattern_exerts_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter) (atk : Bool)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (hph : eo.phasedOut = true) :
    Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) cause b?]
      board src srcCtrl ab (.exerts subj who atk) controlLostList = #[] := by
  simp [Game.matchPermanentStatePattern, GameEvent.change, hph]

/-- `TriggerPattern.exerts` does not fire when `actor` fails the `who` player filter. -/
theorem Game.matchPermanentStatePattern_exerts_actor_mismatch_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter) (atk : Bool)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (hmis : post.matchTriggerPlayerFilter src srcCtrl who actor = false) :
    Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) cause b?]
      board src srcCtrl ab (.exerts subj who atk) controlLostList = #[] := by
  cases hph : eo.phasedOut <;> cases atk <;>
    simp [Game.matchPermanentStatePattern, GameEvent.change, hph, hmis]

/-- `TriggerPattern.exerts` does not fire when the exerted object fails `subj`. -/
theorem Game.matchPermanentStatePattern_exerts_pred_mismatch_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (who : PlayerFilter) (atk : Bool)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (actor : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (hmis : post.evalTriggerPred src srcCtrl (Game.findTriggerEventObj post eo) subj = false) :
    Game.matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.exerted eo actor)) cause b?]
      board src srcCtrl ab (.exerts subj who atk) controlLostList = #[] := by
  cases hph : eo.phasedOut <;> cases atk <;>
    simp [Game.matchPermanentStatePattern, GameEvent.change, hph, hmis]

/-! ### 6. Concrete Non-Vacuity Witnesses -/

private def exWitnessObj (tapped phasedOut : Bool) (exerted : Array PlayerId) : GameObject :=
  { id := ⟨1⟩
    printed := { name := "Witness Bear", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    status := { tapped := tapped, phasedOut := phasedOut, exertedUntilNextUntapOf := exerted } }

private def exWitnessGame (o : GameObject) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice" }, { id := ⟨1⟩, name := "Bob" }]
    objects := #[o]
    nextObjectId := 2
    currentBatch := some (⟨1⟩, none) }

private theorem exWitnessGame_findObjectIdx? (o : GameObject) (hid : o.id = ⟨1⟩) :
    (exWitnessGame o).findObjectIdx? ⟨1⟩ = some 0 := by
  unfold Game.findObjectIdx? exWitnessGame
  dsimp only
  simp only [Array.size_singleton, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte]
  exact Array.findIdx?_eq_some_iff_getElem.mpr ⟨by simp, by simp [hid], fun j hj => by omega⟩

/-- Kernel-checked concrete witness: exerting an untapped permanent via
`applyPermanentExertRegenEvent (.exerted ..)` adds `⟨0⟩` to `exertedUntilNextUntapOf` while
leaving `tapped = false`, and re-exerting by `⟨0⟩` is idempotent (CR 701.43a–b). -/
theorem Game.concrete_cr701_43_untapped_and_idempotent_witness :
    let o := exWitnessObj false false #[]
    let g := exWitnessGame o
    let eo : EventObject := { id := some ⟨1⟩ }
    let g1 := g.applyPermanentExertRegenEvent (.exerted eo ⟨0⟩)
    let g2 := g1.applyPermanentExertRegenEvent (.exerted eo ⟨0⟩)
    (g1.findObject? ⟨1⟩).map (fun x => (x.status.exertedUntilNextUntapOf, x.status.tapped)) =
      some (#[⟨0⟩], false) ∧
    g2.findObject? ⟨1⟩ = g1.findObject? ⟨1⟩ := by
  intro o g eo g1 g2
  have hidx : g.findObjectIdx? ⟨1⟩ = some 0 := exWitnessGame_findObjectIdx? o rfl
  constructor
  · have h := applyPermanentExertRegenEvent_exerted_exact g eo ⟨1⟩ ⟨0⟩ 0 rfl hidx
    dsimp only [g1]
    rw [h]
    simp [g, o, exWitnessGame, exWitnessObj]
  · exact applyPermanentExertRegenEvent_exerted_idempotent_same_actor g eo ⟨1⟩ ⟨0⟩ 0 rfl hidx

/-- Kernel-checked concrete witness: exerting a phased-out permanent via `exertPermanent` is a
no-op returning `false` (CR 701.43c / 702.26b), while `exertCleared` still clears `⟨0⟩` on a
phased-out permanent while preserving `⟨1⟩` (CR 702.26d). -/
theorem Game.concrete_cr701_43_phasedOut_guard_and_clear_witness :
    let o := exWitnessObj true true #[⟨0⟩, ⟨1⟩]
    let g := exWitnessGame o
    let eo : EventObject := { id := some ⟨1⟩ }
    let resEx := g.exertPermanent o ⟨0⟩ (.oneShotEffect none none (some ⟨0⟩))
    let gClr := g.applyPermanentExertRegenEvent (.exertCleared eo ⟨0⟩)
    resEx.2 = false ∧
      (gClr.findObject? ⟨1⟩).map (fun x => (x.status.phasedOut, x.status.exertedUntilNextUntapOf)) =
        some (true, #[⟨1⟩]) := by
  intro o g eo resEx gClr
  have hidx : g.findObjectIdx? ⟨1⟩ = some 0 := exWitnessGame_findObjectIdx? o rfl
  constructor
  · have h := exertPermanent_notOnBattlefield g o ⟨0⟩ (.oneShotEffect none none (some ⟨0⟩)) rfl
    simp [resEx, h]
  · have h := applyPermanentExertRegenEvent_exertCleared_exact g eo ⟨1⟩ ⟨0⟩ 0 rfl hidx
    dsimp only [gClr]
    rw [h]
    simp [g, o, exWitnessGame, exWitnessObj]

end Mtg.Engine
