import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Triggers
import Mtg.Engine.Game.Interpreter.Common

/-!
# Targeting, SpellTargets & Interpreter Contracts (`Mtg.Engine.Proofs.RulesTargetingInterp`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 7 covering:
- `TargetSpec` / `Game.Targeting` / `Game.SpellTargets`:
  - `TargetSlot.width_pos`, `TargetSpec.slots_size_le_totalPositions`,
    `TargetSpec.append_slots_size`, `TargetSpec.append_totalPositions`
  - `shiftInstrTargetSlots_zero`, `combineTriggerModes_slot_bounds`
  - `pruneInactiveOnlyIfSpec_size_le`, `pruneInactiveOnlyIfSpec_crossSlot_lt`
  - `targetSpecMentionsChosenX_none`
  - `targetsAllIllegalForSpec_false_of_empty_spec`,
    `targetsAllIllegalForSpec_false_of_empty_targets`,
    `targetsAllIllegalForSpec_true_requires_nonempty`,
    `targetsAllIllegalForSpec_no_constraints_iff` (CR 608.2b / 115.1c)
- `Game.Interpreter.Common`:
  - `stepOutcomeCauseMatches_none`, `stepOutcomeCauseMatches_stateBased`,
    `stepOutcomeCauseMatches_turnBased`, `stepOutcomeCauseMatches_oneShotEffect`
  - `mergeStepOutcomeResult_none`, `mergeStepOutcomeResult_some_empty`,
    `mergeStepOutcomeResult_nonempty_fields`
  - `summarizeStepOutcome_eq_slice`, `summarizeStepOutcome_empty_slice`,
    `summarizeStepOutcome_override_empty`, `summarizeStepOutcome_nonempty_override`.
-/

namespace Mtg.Engine

/-! ### 1. `TargetSpec` Width, Append & Slot-Index Bounds -/

theorem TargetSlot.width_pos (s : TargetSlot) : 1 ≤ s.width :=
  Nat.le_max_left 1 _

theorem TargetSpec.append_slots_size (a b : TargetSpec) :
    (a.append b).slots.size = a.slots.size + b.slots.size := by
  simp [TargetSpec.append]

theorem TargetSpec.append_totalPositions (a b : TargetSpec) :
    (a.append b).totalPositions = a.totalPositions + b.totalPositions := by
  unfold TargetSpec.totalPositions TargetSpec.append
  dsimp only
  simp only [← Array.foldl_toList, Array.toList_append, List.foldl_append]
  have hshift : ∀ (ls : List TargetSlot) (init : Nat),
      ls.foldl (fun acc s => acc + s.width) init =
        init + ls.foldl (fun acc s => acc + s.width) 0 := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons s rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + s.width), ih (0 + s.width)]
      omega
  exact hshift b.slots.toList _

theorem TargetSpec.slots_size_le_totalPositions (ts : TargetSpec) :
    ts.slots.size ≤ ts.totalPositions := by
  unfold TargetSpec.totalPositions
  rw [← Array.foldl_toList]
  have hlen : ts.slots.size = ts.slots.toList.length := rfl
  rw [hlen]
  have hfold : ∀ (ls : List TargetSlot) (init : Nat),
      init + ls.length ≤ ls.foldl (fun acc s => acc + s.width) init := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons s rest ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have hw := s.width_pos
      have h := ih (init + s.width)
      omega
  simpa using hfold ts.slots.toList 0

namespace Game

/-! ### 2. `SpellTargets` & `Targeting` Contracts -/

theorem shiftInstrTargetSlots_zero (instr : Instruction) :
    shiftInstrTargetSlots 0 instr = instr := rfl

private theorem foldl_append_slots_size (init : TargetSpec) (ms : List Effect) :
    (ms.foldl (fun s m => s.append (modeTargetSpec m)) init).slots.size =
      init.slots.size + (ms.map (fun m => (modeTargetSpec m).slots.size)).sum := by
  induction ms generalizing init with
  | nil => simp
  | cons m rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, TargetSpec.append_slots_size]
    omega

private theorem foldl_slotOff_eq_sum_targeted (ms : List Effect) (acc0 : Array Instruction) (off0 : Nat) :
    (ms.foldl (fun (acc, slotOff) m =>
      let body' := shiftInstrTargetSlots slotOff m.body
      let nextOff := if m.requiresTarget then slotOff + (modeTargetSpec m).slots.size else slotOff
      (acc.push body', nextOff)) (acc0, off0)).2 =
      off0 + ((ms.filter (·.requiresTarget)).map (fun m => (modeTargetSpec m).slots.size)).sum := by
  induction ms generalizing acc0 off0 with
  | nil => simp
  | cons m rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih]
    cases hm : m.requiresTarget <;> simp [Nat.add_assoc]

/-- `combineTriggerModes` preserves target-slot alignment: every targeted mode's
shifted slot indices lie strictly within `combined.targets.slots.size ≤ combined.targets.totalPositions`. -/
theorem combineTriggerModes_slot_bounds (modes : Array Effect) (chosen : Array Nat)
    (comb : Effect) (h : combineTriggerModes modes chosen = some comb) :
    let picked := (chosen.qsort (· < ·)).filterMap (modes[·]?)
    comb.targets.slots.size ≤ comb.targets.totalPositions ∧
    (∀ k (hk : k < picked.size),
      let pref := picked.toList.take k
      let off := ((pref.filter (·.requiresTarget)).map (fun m => (modeTargetSpec m).slots.size)).sum
      picked[k].requiresTarget = true →
        off + (modeTargetSpec picked[k]).slots.size ≤ comb.targets.slots.size ∧
        off + (modeTargetSpec picked[k]).slots.size ≤ comb.targets.totalPositions) := by
  intro picked
  have hlePos := comb.targets.slots_size_le_totalPositions
  refine ⟨hlePos, fun k hk hreq => ?_⟩
  have hcombSlots : comb.targets.slots.size =
      ((picked.toList.filter (·.requiresTarget)).map (fun m => (modeTargetSpec m).slots.size)).sum := by
    unfold combineTriggerModes at h
    dsimp only at h
    change (match picked.toList with
      | [] => none
      | [e] => some e
      | es =>
        let targeted := picked.filter (·.requiresTarget)
        let targets : TargetSpec :=
          match targeted.toList with
          | [] => .none
          | [t0] => modeTargetSpec t0
          | t0 :: tRest =>
            tRest.foldl (fun s m => s.append (modeTargetSpec m)) (modeTargetSpec t0)
        let (shiftedBodies, _) := es.foldl (fun (acc, slotOff) m =>
          let body' := shiftInstrTargetSlots slotOff m.body
          let nextOff := if m.requiresTarget then slotOff + (modeTargetSpec m).slots.size else slotOff
          (acc.push body', nextOff)) (#[], 0)
        some { targets, body := .seq shiftedBodies }) = some comb at h
    cases hp : picked.toList with
    | nil => simp [hp] at h
    | cons e1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [hp, Option.some.injEq] at h
        subst h
        have hk0 : k = 0 := by
          have : picked.size = 1 := by rw [← Array.length_toList, hp]; rfl
          omega
        subst hk0
        have he1 : picked[0] = e1 := by
          rw [← Array.getElem_toList hk]; simp [hp]
        rw [he1] at hreq
        simp [hreq, modeTargetSpec]
      | cons e2 rest2 =>
        simp only [hp, Option.some.injEq] at h
        subst h
        dsimp only
        have hfilt : (picked.filter (·.requiresTarget)).toList =
            (e1 :: e2 :: rest2).filter (·.requiresTarget) := by
          rw [Array.toList_filter, hp]
        rw [hfilt]
        cases hf : (e1 :: e2 :: rest2).filter (·.requiresTarget) with
        | nil => rfl
        | cons t0 tRest =>
          cases tRest with
          | nil => simp
          | cons t1 tRest' =>
            dsimp only
            rw [foldl_append_slots_size]
            simp only [List.map_cons, List.sum_cons]
  have hsplit : picked.toList = picked.toList.take k ++ picked[k] :: picked.toList.drop (k + 1) := by
    have hkL : k < picked.toList.length := hk
    have hget : picked.toList[k]'hkL = picked[k]'hk := Array.getElem_toList hk
    have hdrop : picked.toList.drop k = picked[k] :: picked.toList.drop (k + 1) := by
      rw [← hget]
      exact List.drop_eq_getElem_cons hkL
    rw [← hdrop, List.take_append_drop]
  have hsum :
      ((picked.toList.take k |>.filter (·.requiresTarget)).map (fun m => (modeTargetSpec m).slots.size)).sum +
        (modeTargetSpec picked[k]).slots.size ≤
      ((picked.toList.filter (·.requiresTarget)).map (fun m => (modeTargetSpec m).slots.size)).sum := by
    conv => rhs; rw [hsplit]
    simp only [List.filter_append, List.filter_cons, hreq, ↓reduceIte,
      List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  rw [hcombSlots]
  exact ⟨hsum, Nat.le_trans hsum (hcombSlots ▸ hlePos)⟩

private theorem astFold_foldArray_empty {α β : Type} (f : AstFold α)
    (step : α → β → α) (acc : α) :
    f.foldArray step acc #[] = acc :=
  (ExprFold.foldArrayAttach_rel f.expr Eq (fun _ => rfl) (fun _ _ _ => Eq.trans)
    #[] acc (fun a x _ => step a x) (fun _ _ hx => by simp at hx)).symm

private theorem astFold_foldTargetSpec_none {α : Type} (f : AstFold α) (acc : α) :
    f.foldTargetSpec acc .none = acc := by
  unfold AstFold.foldTargetSpec TargetSpec.none
  dsimp only
  rw [astFold_foldArray_empty, astFold_foldArray_empty]
  split <;> rfl

theorem targetSpecMentionsChosenX_none :
    targetSpecMentionsChosenX .none = false := by
  unfold targetSpecMentionsChosenX
  exact astFold_foldTargetSpec_none _ false

private theorem foldl_filter_indexed_size_le {α : Type} (pred : α → Bool)
    (ls : List α) (acc : Array (Nat × α)) (i : Nat) :
    (ls.foldl (fun (p : Array (Nat × α) × Nat) s =>
      (if pred s then p.1.push (p.2, s) else p.1, p.2 + 1)) (acc, i)).1.size ≤
      acc.size + ls.length := by
  induction ls generalizing acc i with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases hp : pred s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := ih acc (i + 1)
      omega
    | true =>
      simp only [↓reduceIte]
      have h := ih (acc.push (i, s)) (i + 1)
      simp only [Array.size_push] at h
      omega

theorem pruneInactiveOnlyIfSpec_size_le (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none) :
    (g.pruneInactiveOnlyIfSpec caster spec sourceId stackSelfId chosenXOverride).slots.size ≤
      spec.slots.size := by
  unfold pruneInactiveOnlyIfSpec
  split
  · exact Nat.le_refl _
  · dsimp only
    rw [Array.size_map, ← Array.foldl_toList]
    refine Nat.le_trans (foldl_filter_indexed_size_le _ spec.slots.toList #[] 0) ?_
    simp

theorem pruneInactiveOnlyIfSpec_crossSlot_lt (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (hspec : ∀ c ∈ spec.crossSlotConstraints, ∀ idx ∈ c.slots, idx < spec.slots.size) :
    let res := g.pruneInactiveOnlyIfSpec caster spec sourceId stackSelfId chosenXOverride
    ∀ c ∈ res.crossSlotConstraints, ∀ idx ∈ c.slots, idx < res.slots.size := by
  dsimp only
  unfold pruneInactiveOnlyIfSpec
  split
  · exact hspec
  · dsimp only
    intro c hc idx hidx
    obtain ⟨c0, _, hres⟩ := Array.mem_filterMap.mp hc
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      obtain ⟨oldIdx, _, hfind⟩ := Array.mem_filterMap.mp hidx
      have hlt := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
      simpa [Array.size_map] using hlt
    · cases hres

theorem targetsAllIllegalForSpec_false_of_empty_spec (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skipped : Array Nat := #[]) (sourceId stackSelfId : Option ObjectId := none)
    (hemp : spec.isEmpty = true) :
    g.targetsAllIllegalForSpec controller spec targets skipped sourceId stackSelfId = false := by
  unfold targetsAllIllegalForSpec
  simp [hemp]

theorem targetsAllIllegalForSpec_false_of_empty_targets (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skipped : Array Nat := #[]) (sourceId stackSelfId : Option ObjectId := none)
    (hemp : targets.isEmpty = true) :
    g.targetsAllIllegalForSpec controller spec targets skipped sourceId stackSelfId = false := by
  unfold targetsAllIllegalForSpec
  simp [hemp]

theorem targetsAllIllegalForSpec_true_requires_nonempty (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skipped : Array Nat := #[]) (sourceId stackSelfId : Option ObjectId := none)
    (h : g.targetsAllIllegalForSpec controller spec targets skipped sourceId stackSelfId = true) :
    spec.isEmpty = false ∧ targets.isEmpty = false := by
  cases hs : spec.isEmpty with
  | true =>
    rw [targetsAllIllegalForSpec_false_of_empty_spec g controller spec targets skipped sourceId stackSelfId hs] at h
    cases h
  | false =>
    cases ht : targets.isEmpty with
    | true =>
      rw [targetsAllIllegalForSpec_false_of_empty_targets g controller spec targets skipped sourceId stackSelfId ht] at h
      cases h
    | false => exact ⟨rfl, rfl⟩

private theorem empty_bad_positions_eq (survivingPairs : Array (Nat × Target)) (isMulti : Bool) :
    (if survivingPairs.isEmpty then true
     else if !isMulti then !(#[] : Array Nat).isEmpty
     else (survivingPairs.filter fun (s, _) => !(#[] : Array Nat).contains s).isEmpty) =
    survivingPairs.isEmpty := by
  cases hemp : survivingPairs.isEmpty with
  | true => rfl
  | false =>
    cases isMulti with
    | false => rfl
    | true =>
      have hfilt : (survivingPairs.filter fun (s, _) => !(#[] : Array Nat).contains s) = survivingPairs := by
        simp
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hfilt, hemp]

private theorem filterMap_mapIdx_isEmpty_iff {α β : Type} (xs : Array α) (f : Nat × α → Option β) :
    ((xs.mapIdx fun i x => (i, x)).filterMap f).isEmpty = true ↔
      ∀ i (hi : i < xs.size), f (i, xs[i]) = none := by
  constructor
  · intro hemp i hi
    cases hc : f (i, xs[i]) with
    | none => rfl
    | some p =>
      exfalso
      have hmem : p ∈ (xs.mapIdx fun j x => (j, x)).filterMap f := by
        apply Array.mem_filterMap.mpr
        refine ⟨(i, xs[i]), ?_, hc⟩
        have hidx : i < (xs.mapIdx fun j x => (j, x)).size := by simpa using hi
        have hget : (xs.mapIdx fun j x => (j, x))[i]'hidx = (i, xs[i]) := by simp
        rw [← hget]
        exact Array.getElem_mem hidx
      have hnil := Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hemp)
      rw [hnil] at hmem
      simp at hmem
  · intro hall
    apply Array.isEmpty_iff_size_eq_zero.mpr
    cases hsz : ((xs.mapIdx fun i x => (i, x)).filterMap f).size with
    | zero => rfl
    | succ n =>
      exfalso
      have hpos : 0 < ((xs.mapIdx fun i x => (i, x)).filterMap f).size := by omega
      have hmem := Array.getElem_mem hpos
      obtain ⟨⟨i, t⟩, hmi, hcp⟩ := Array.mem_filterMap.mp hmem
      obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hmi
      have hjLt : j < xs.size := by simpa using hj
      simp only [Array.getElem_mapIdx, Prod.mk.injEq] at hjEq
      obtain ⟨rfl, rfl⟩ := hjEq
      rw [hall j hjLt] at hcp
      cases hcp

/-- CR 608.2b / 115.1c characterization when `spec` has no group constraints:
`targetsAllIllegalForSpec` returns `true` if and only if `spec` is non-empty,
`targets` is non-empty, and every announced target is illegal for its own
non-skipped slot (and not rescued by a following empty slot when the current
slot allows zero). -/
theorem targetsAllIllegalForSpec_no_constraints_iff (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skipped : Array Nat := #[]) (sourceId stackSelfId : Option ObjectId := none)
    (hnoGrp : spec.constraintPosGroups.isEmpty = true) :
    g.targetsAllIllegalForSpec controller spec targets skipped sourceId stackSelfId = true ↔
      spec.isEmpty = false ∧ targets.isEmpty = false ∧
      let posIndices := activeTargetPosIndices spec targets skipped
      let announcedSlots := targetSlotsForPosIndices spec posIndices targets
      ∀ i (hi : i < targets.size),
        let t := targets[i]
        let pos := posIndices[i]?.getD i
        let slot := spec.slotAtPos pos
        let legal := g.legalTargetsForSlot controller slot sourceId stackSelfId announcedSlots
        legal.contains t = false ∧
        (skipped.isEmpty && spec.isMultiSlot && slot.allowsZero &&
            (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty →
          ∀ nextSlot, spec.slots[spec.slotIndexOfPos pos + 1]? = some nextSlot →
            (g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots).contains t = false) := by
  cases hs : spec.isEmpty with
  | true =>
    simp [targetsAllIllegalForSpec_false_of_empty_spec g controller spec targets skipped sourceId stackSelfId hs]
  | false =>
    cases ht : targets.isEmpty with
    | true =>
      simp [targetsAllIllegalForSpec_false_of_empty_targets g controller spec targets skipped sourceId stackSelfId ht]
    | false =>
      have hgrpNil : spec.constraintPosGroups = #[] :=
        Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hnoGrp)
      unfold targetsAllIllegalForSpec
      simp only [hs, ht, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
      rw [hgrpNil, Array.foldl_empty, empty_bad_positions_eq, filterMap_mapIdx_isEmpty_iff]
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      dsimp only
      cases hl : (g.legalTargetsForSlot controller
          (spec.slotAtPos ((activeTargetPosIndices spec targets skipped)[i]?.getD i))
          sourceId stackSelfId
          (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skipped) targets)).contains targets[i] with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        cases hskip : (skipped.isEmpty && spec.isMultiSlot &&
            (spec.slotAtPos ((activeTargetPosIndices spec targets skipped)[i]?.getD i)).allowsZero &&
            ((targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skipped) targets)[spec.slotIndexOfPos
              ((activeTargetPosIndices spec targets skipped)[i]?.getD i) + 1]?.getD #[]).isEmpty) with
        | false => simp
        | true =>
          simp only [↓reduceIte, true_implies]
          cases hns : spec.slots[spec.slotIndexOfPos
              ((activeTargetPosIndices spec targets skipped)[i]?.getD i) + 1]? with
          | none => simp
          | some ns =>
            simp only [Option.some.injEq, forall_eq']
            cases (g.legalTargetsForSlot controller ns sourceId stackSelfId
              (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skipped) targets)).contains targets[i] <;>
              simp

/-! ### 3. `Interpreter/Common`: `summarizeStepOutcome` Slice & Override Contracts -/

theorem stepOutcomeCauseMatches_none (eid : EffectId) (e : GameEvent)
    (h : e.cause? = none) :
    stepOutcomeCauseMatches eid e = true := by
  simp [stepOutcomeCauseMatches, h]

theorem stepOutcomeCauseMatches_stateBased (eid : EffectId) (e : GameEvent)
    (sba : StateBasedAction) (h : e.cause? = some (.stateBased sba)) :
    stepOutcomeCauseMatches eid e = false := by
  simp [stepOutcomeCauseMatches, h, EventCause.oneShotEffectId?]

theorem stepOutcomeCauseMatches_turnBased (eid : EffectId) (e : GameEvent)
    (tba : TurnBasedAction) (h : e.cause? = some (.turnBased tba)) :
    stepOutcomeCauseMatches eid e = false := by
  simp [stepOutcomeCauseMatches, h, EventCause.oneShotEffectId?]

theorem stepOutcomeCauseMatches_oneShotEffect (eid id : EffectId)
    (src : Option ObjectId) (ctrl : Option PlayerId) (e : GameEvent)
    (h : e.cause? = some (.oneShotEffect (some id) src ctrl)) :
    stepOutcomeCauseMatches eid e = decide (id.raw ≥ eid.raw) := by
  simp [stepOutcomeCauseMatches, h, EventCause.oneShotEffectId?]

theorem mergeStepOutcomeResult_none (out : StepOutcome) :
    mergeStepOutcomeResult out none = out := rfl

theorem mergeStepOutcomeResult_some_empty (out : StepOutcome) :
    mergeStepOutcomeResult out (some {}) = {} := by
  have heq : (({} : StepOutcome) == {}) = true := rfl
  simp [mergeStepOutcomeResult, heq]

theorem mergeStepOutcomeResult_nonempty_fields (out ov : StepOutcome)
    (hne : (ov == {}) = false) :
    let m := mergeStepOutcomeResult out (some ov)
    m.succeeded = (out.succeeded || ov.succeeded) ∧
    m.chosenName? = ov.chosenName?.orElse (fun _ => out.chosenName?) ∧
    m.movedCount = max out.movedCount ov.movedCount ∧
    m.maxMovedPerPlayer = max out.maxMovedPerPlayer ov.maxMovedPerPlayer ∧
    m.createdCount = max out.createdCount ov.createdCount ∧
    m.damageDealt = max out.damageDealt ov.damageDealt ∧
    m.excessDamage = max out.excessDamage ov.excessDamage ∧
    m.oddCount = max out.oddCount ov.oddCount ∧
    m.evenCount = max out.evenCount ov.evenCount := by
  simp [mergeStepOutcomeResult, hne]

theorem summarizeStepOutcome_eq_slice (g : Game) (startIdx : Nat) (eid : EffectId)
    (override? : Option StepOutcome := none) :
    g.summarizeStepOutcome startIdx eid override? =
      mergeStepOutcomeResult
        (((g.events.extract (min startIdx g.events.size) g.events.size).foldl
          (fun st e => if stepOutcomeCauseMatches eid e then summarizeStepOutcomeEvent st e else st)
          ({}, #[])).1)
        override? := rfl

theorem summarizeStepOutcome_empty_slice (g : Game) (startIdx : Nat) (eid : EffectId)
    (override? : Option StepOutcome := none) (hle : g.events.size ≤ startIdx) :
    g.summarizeStepOutcome startIdx eid override? = mergeStepOutcomeResult {} override? := by
  unfold summarizeStepOutcome
  have hmin : min startIdx g.events.size = g.events.size := Nat.min_eq_right hle
  rw [hmin]
  have hemp : g.events.extract g.events.size g.events.size = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    simp
  rw [hemp]
  rfl

theorem summarizeStepOutcome_override_empty (g : Game) (startIdx : Nat) (eid : EffectId) :
    g.summarizeStepOutcome startIdx eid (some {}) = {} := by
  unfold summarizeStepOutcome
  exact mergeStepOutcomeResult_some_empty _

theorem summarizeStepOutcome_nonempty_override (g : Game) (startIdx : Nat) (eid : EffectId)
    (ov : StepOutcome) (hne : (ov == {}) = false) :
    let out := g.summarizeStepOutcome startIdx eid none
    let m := g.summarizeStepOutcome startIdx eid (some ov)
    m.succeeded = (out.succeeded || ov.succeeded) ∧
    m.chosenName? = ov.chosenName?.orElse (fun _ => out.chosenName?) ∧
    m.movedCount = max out.movedCount ov.movedCount ∧
    m.maxMovedPerPlayer = max out.maxMovedPerPlayer ov.maxMovedPerPlayer ∧
    m.createdCount = max out.createdCount ov.createdCount ∧
    m.damageDealt = max out.damageDealt ov.damageDealt ∧
    m.excessDamage = max out.excessDamage ov.excessDamage ∧
    m.oddCount = max out.oddCount ov.oddCount ∧
    m.evenCount = max out.evenCount ov.evenCount := by
  simpa [summarizeStepOutcome, mergeStepOutcomeResult_none] using
    mergeStepOutcomeResult_nonempty_fields
      (((g.events.extract (min startIdx g.events.size) g.events.size).foldl
        (fun st e => if stepOutcomeCauseMatches eid e then summarizeStepOutcomeEvent st e else st)
        ({}, #[])).1)
      ov hne

end Game
end Mtg.Engine
