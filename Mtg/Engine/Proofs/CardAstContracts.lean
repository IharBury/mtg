import Mtg.Engine.Card.CardDef
import Mtg.Engine.Proofs.CardKeywordHelpers

/-!
# Targeting, Keyword Expansion & `CardDef` Contract Proofs (`Mtg.Engine.Proofs.CardAstContracts`)

Non-precompiled Tier-B kernel-checked post-condition theorems for `CountRange`,
`TargetSpec`, `KeywordAbility.expand`, `beqCardDef`, and `CardDef.withKeyword`.
-/

namespace Mtg.Engine

/-! ### `Targeting` Post-Conditions -/

namespace CountRange

theorem ofBounds_min_le_maxCount? (minN maxN m : Nat)
    (hm : (CountRange.ofBounds minN maxN).maxCount? = some m) :
    (CountRange.ofBounds minN maxN).minCount ≤ m := by
  by_cases h0 : minN = 0
  · simp [ofBounds, h0, minCount, maxCount?] at hm ⊢
  · by_cases heq : minN = max minN maxN
    · have hbeq : (minN == max minN maxN) = true := beq_iff_eq.mpr heq
      simp only [ofBounds, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hbeq,
        minCount, maxCount?, Option.some.injEq] at hm ⊢
      omega
    · have hbeq : (minN == max minN maxN) = false := beq_false_of_ne heq
      simp only [ofBounds, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hbeq,
        minCount, maxCount?, Option.some.injEq] at hm ⊢
      omega

theorem ofBounds_min_le_max (minN maxN : Nat) (fallback : Nat := 100) :
    (CountRange.ofBounds minN maxN).minCount ≤ (CountRange.ofBounds minN maxN).maxCount fallback := by
  unfold maxCount
  unfold ofBounds
  dsimp only
  split
  · simp [minCount, maxCount?]
  · split
    · simp [minCount, maxCount?]
    · simp [minCount, maxCount?]; omega

end CountRange

namespace TargetSpec

theorem resolveChosenXBounds_slots_size (ts : TargetSpec) (x : Nat) :
    (ts.resolveChosenXBounds x).slots.size = ts.slots.size := by
  simp [resolveChosenXBounds]

theorem resolveEventAmountBounds_slots_size (ts : TargetSpec) (amt : Nat) :
    (ts.resolveEventAmountBounds amt).slots.size = ts.slots.size := by
  simp [resolveEventAmountBounds]

private def slotsWidthSumFrom (slots : Array TargetSlot) (i : Nat) : Nat :=
  if h : i < slots.size then
    slots[i].width + slotsWidthSumFrom slots (i + 1)
  else 0
termination_by slots.size - i

private theorem slotsWidthSumFrom_lt (slots : Array TargetSlot) {i : Nat} (h : i < slots.size) :
    slotsWidthSumFrom slots i = slots[i].width + slotsWidthSumFrom slots (i + 1) := by
  rw [slotsWidthSumFrom.eq_def]
  simp [h]

private theorem slotsWidthSumFrom_ge (slots : Array TargetSlot) {i : Nat} (h : ¬ i < slots.size) :
    slotsWidthSumFrom slots i = 0 := by
  rw [slotsWidthSumFrom.eq_def]
  simp [h]

private theorem foldl_width_eq_add_sumFrom (slots : Array TargetSlot) (i acc : Nat) :
    (slots.toList.drop i).foldl (fun a s => a + s.width) acc = acc + slotsWidthSumFrom slots i := by
  by_cases h : i < slots.size
  · rw [slotsWidthSumFrom_lt slots h]
    have hdrop : slots.toList.drop i = slots[i] :: slots.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simpa using h)
    rw [hdrop, List.foldl_cons, foldl_width_eq_add_sumFrom slots (i + 1)]
    omega
  · rw [slotsWidthSumFrom_ge slots h]
    have hge : slots.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.drop_of_length_le hge]
    simp
termination_by slots.size - i

private theorem totalPositions_eq_sumFrom_zero (ts : TargetSpec) :
    ts.totalPositions = slotsWidthSumFrom ts.slots 0 := by
  unfold totalPositions
  rw [← Array.foldl_toList]
  have h := foldl_width_eq_add_sumFrom ts.slots 0 0
  simpa using h

private theorem posRangeOfSlot_go_bounds (ts : TargetSpec) (slotIdx i cursor : Nat) :
    (posRangeOfSlot.go ts slotIdx i cursor).1 ≤ (posRangeOfSlot.go ts slotIdx i cursor).2 ∧
    (posRangeOfSlot.go ts slotIdx i cursor).2 ≤ cursor + slotsWidthSumFrom ts.slots i := by
  rw [posRangeOfSlot.go.eq_def]
  split
  · rename_i h
    rw [slotsWidthSumFrom_lt ts.slots h]
    split
    · dsimp only; omega
    · have ih := posRangeOfSlot_go_bounds ts slotIdx (i + 1) (cursor + ts.slots[i].width)
      dsimp only
      omega
  · rename_i h
    rw [slotsWidthSumFrom_ge ts.slots h]
    simp
termination_by ts.slots.size - i

theorem posRangeOfSlot_bounds (ts : TargetSpec) (slotIdx : Nat) :
    let (lo, hi) := ts.posRangeOfSlot slotIdx
    lo ≤ hi ∧ hi ≤ ts.totalPositions := by
  rw [totalPositions_eq_sumFrom_zero]
  have h := posRangeOfSlot_go_bounds ts slotIdx 0 0
  simpa [posRangeOfSlot] using h

private theorem pushRange_lt (hi p : Nat) (acc : Array Nat) (ub : Nat)
    (hhi : hi ≤ ub) (hacc : ∀ x ∈ acc, x < ub) :
    ∀ x ∈ collectCrossSlotPositions.pushRange hi p acc, x < ub := by
  unfold collectCrossSlotPositions.pushRange
  split
  · rename_i hp
    apply pushRange_lt hi (p + 1) _ ub hhi
    intro x hx
    split at hx
    · exact hacc x hx
    · rcases Array.mem_push.mp hx with hmem | rfl
      · exact hacc x hmem
      · omega
  · exact hacc
termination_by hi - p

theorem collectCrossSlotPositions_lt_totalPositions (ts : TargetSpec) (slotIndices : Array Nat) :
    ∀ pos ∈ ts.collectCrossSlotPositions slotIndices, pos < ts.totalPositions := by
  unfold collectCrossSlotPositions
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List Nat) (acc : Array Nat),
      (∀ x ∈ acc, x < ts.totalPositions) →
      ∀ x ∈ xs.foldl (fun grp si =>
        let (lo, hi) := ts.posRangeOfSlot si
        collectCrossSlotPositions.pushRange hi lo grp) acc, x < ts.totalPositions := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons si rest ih =>
      intro acc hacc
      apply ih
      have hb := posRangeOfSlot_bounds ts si
      exact pushRange_lt (ts.posRangeOfSlot si).2 (ts.posRangeOfSlot si).1 acc ts.totalPositions hb.2 hacc
  exact hfold slotIndices.toList #[] (by simp)

private theorem intraSlotDistinctGroups_go_lt (ts : TargetSpec) (i cursor : Nat)
    (groups : Array (Array Nat))
    (hgroups : ∀ grp ∈ groups, ∀ pos ∈ grp, pos < cursor + slotsWidthSumFrom ts.slots i) :
    ∀ grp ∈ intraSlotDistinctGroups.go ts i cursor groups,
      ∀ pos ∈ grp, pos < cursor + slotsWidthSumFrom ts.slots i := by
  unfold intraSlotDistinctGroups.go
  split
  · rename_i h
    have hsum := slotsWidthSumFrom_lt ts.slots h
    have hnext := intraSlotDistinctGroups_go_lt ts (i + 1) (cursor + ts.slots[i].width)
      (if ts.slots[i].width > 1 then groups.push ((List.range ts.slots[i].width).toArray.map (· + cursor)) else groups)
    have hgroups' : ∀ grp ∈ (if ts.slots[i].width > 1 then groups.push ((List.range ts.slots[i].width).toArray.map (· + cursor)) else groups),
        ∀ pos ∈ grp, pos < cursor + ts.slots[i].width + slotsWidthSumFrom ts.slots (i + 1) := by
      intro grp hgrp pos hpos
      split at hgrp
      · rcases Array.mem_push.mp hgrp with hmem | rfl
        · have := hgroups grp hmem pos hpos; omega
        · simp only [Array.mem_map, List.mem_toArray, List.mem_range] at hpos
          rcases hpos with ⟨k, hk, rfl⟩
          omega
      · have := hgroups grp hgrp pos hpos; omega
    have hres := hnext hgroups'
    intro grp hgrp pos hpos
    have := hres grp hgrp pos hpos
    omega
  · exact hgroups
termination_by ts.slots.size - i

theorem distinctPosGroups_lt_totalPositions (ts : TargetSpec) :
    ∀ grp ∈ ts.distinctPosGroups, ∀ pos ∈ grp, pos < ts.totalPositions := by
  unfold distinctPosGroups
  rw [← Array.foldl_toList]
  have hinit : ∀ grp ∈ ts.intraSlotDistinctGroups, ∀ pos ∈ grp, pos < ts.totalPositions := by
    rw [totalPositions_eq_sumFrom_zero]
    have h := intraSlotDistinctGroups_go_lt ts 0 0 #[] (by simp)
    simpa [intraSlotDistinctGroups] using h
  have hfold : ∀ (cs : List CrossSlotConstraint) (acc : Array (Array Nat)),
      (∀ grp ∈ acc, ∀ pos ∈ grp, pos < ts.totalPositions) →
      ∀ grp ∈ cs.foldl (fun groups c =>
        if c.relation == .distinct then
          let grp := ts.collectCrossSlotPositions c.slots
          if grp.size > 1 then groups.push grp else groups
        else groups) acc, ∀ pos ∈ grp, pos < ts.totalPositions := by
    intro cs
    induction cs with
    | nil => intro acc hacc; exact hacc
    | cons c rest ih =>
      intro acc hacc
      apply ih
      intro grp hgrp pos hpos
      dsimp only at hgrp
      split at hgrp
      · split at hgrp
        · rcases Array.mem_push.mp hgrp with hmem | rfl
          · exact hacc grp hmem pos hpos
          · exact collectCrossSlotPositions_lt_totalPositions ts c.slots pos hpos
        · exact hacc grp hgrp pos hpos
      · exact hacc grp hgrp pos hpos
  exact hfold ts.crossSlotConstraints.toList ts.intraSlotDistinctGroups hinit

private theorem slotAtPos?_go_some (ts : TargetSpec) (pos i cursor idx : Nat) (s : TargetSlot) (off : Nat)
    (hcur : cursor ≤ pos)
    (hres : slotAtPos?.go ts pos i cursor = some (idx, s, off)) :
    idx < ts.slots.size ∧ pos < cursor + slotsWidthSumFrom ts.slots i ∧ off < s.width := by
  unfold slotAtPos?.go at hres
  split at hres
  · rename_i h
    have hsum := slotsWidthSumFrom_lt ts.slots h
    dsimp only at hres
    split at hres
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl⟩
      exact ⟨h, by omega, by omega⟩
    · rename_i hnotlt
      have ih := slotAtPos?_go_some ts pos (i + 1) (cursor + ts.slots[i].width) idx s off (by omega) hres
      exact ⟨ih.1, by omega, ih.2.2⟩
  · cases hres
termination_by ts.slots.size - i

theorem slotAtPos?_some_lt (ts : TargetSpec) (pos idx : Nat) (s : TargetSlot) (off : Nat)
    (hres : ts.slotAtPos? pos = some (idx, s, off)) :
    idx < ts.slots.size ∧ pos < ts.totalPositions ∧ off < s.width := by
  rw [totalPositions_eq_sumFrom_zero]
  have h := slotAtPos?_go_some ts pos 0 0 idx s off (Nat.zero_le pos) hres
  simpa using h

end TargetSpec

/-! ### `KeywordAbility.expand` CR 702.61b / 702.37e Separation -/

namespace KeywordAbility

/-- CR 702.37e / 702.61b: Morph's turn-face-up ability expands into a `SpecialActionSpec`,
leaving `activatedAbilities` empty so Split second never forbids turning a permanent face up. -/
theorem expand_morph_specialAction_separation (cost : CostSpec) :
    (KeywordAbility.expand (.morph cost)).specialActions = #[.turnFaceUp cost] ∧
    (KeywordAbility.expand (.morph cost)).activatedAbilities = #[] :=
  ⟨rfl, rfl⟩

/-- CR 702.62a / 116.2f: Suspend from hand expands into a `SpecialActionSpec`,
leaving `activatedAbilities` empty. -/
theorem expand_suspend_specialAction_separation (counters : Nat) (cost : CostSpec) :
    (KeywordAbility.expand (.suspend counters cost)).specialActions = #[.suspendFromHand counters cost] ∧
    (KeywordAbility.expand (.suspend counters cost)).activatedAbilities = #[] :=
  ⟨rfl, rfl⟩

private theorem array_map_singleton {α β : Type} (f : α → β) (x : α) :
    #[x].map f = #[f x] := by
  simp

/-- CR 113.2c / 702.182a: Multiple instances of job select on the same permanent trigger separately. -/
theorem jobSelect_isCumulative :
    Keyword.jobSelect.isCumulative = true := rfl

/-- CR 113.2c / 702.182a: Merging two job select instances retains both entries. -/
theorem merge_jobSelect_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.jobSelect] #[Keyword.jobSelect] =
      #[Keyword.jobSelect, Keyword.jobSelect] := rfl

/-- CR 702.182a: Job select expands purely to its ETB triggered ability creating a 1/1 colorless
Hero creature token and attaching this Equipment to it, with no static, activated, or
special-action components. -/
theorem expand_jobSelect_triggered :
    (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities = #[{
      word := .when
      pattern := TriggerPattern.thisEnters
      effect := {
        body := .bind ⟨0⟩
          (.create (.tokens .you (.const 1) TokenSpec.jobSelectHero {}))
          (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) } }] ∧
    (KeywordAbility.expand Keyword.jobSelect).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jobSelect).specialActions = #[] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 702.182a / 603.6a / 603.10: Job select's ETB trigger pattern is neither a look-back
trigger nor an attack trigger. -/
theorem expand_jobSelect_pattern_flags :
    ((KeywordAbility.expand Keyword.jobSelect).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  unfold Keyword.jobSelect KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- Keyword-tag matching for `Job select` (`"with job select"` / `"without job select"`). -/
theorem matchesTag_jobSelect :
    Keyword.jobSelect.matchesTag (.simple (.mechanic .jobSelect)) = true := rfl

/-- CR 113.2c / 702.163a: Multiple instances of For Mirrodin! on the same permanent trigger separately. -/
theorem forMirrodin_isCumulative :
    Keyword.forMirrodin.isCumulative = true := rfl

/-- CR 113.2c / 702.163a: Merging two For Mirrodin! instances retains both entries. -/
theorem merge_forMirrodin_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.forMirrodin] #[Keyword.forMirrodin] =
      #[Keyword.forMirrodin, Keyword.forMirrodin] := rfl

/-- CR 702.163a: For Mirrodin! expands purely to its ETB triggered ability creating a 2/2 red
Rebel creature token and attaching this Equipment to it, with no static, activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_forMirrodin_triggered :
    (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities = #[{
      word := .when
      pattern := TriggerPattern.thisEnters
      effect := {
        body := .bind ⟨0⟩
          (.create (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {}))
          (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) } }] ∧
    (KeywordAbility.expand Keyword.forMirrodin).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.163a / 603.6a / 603.10: For Mirrodin!'s ETB trigger pattern is neither a look-back
trigger nor an attack trigger. -/
theorem expand_forMirrodin_pattern_flags :
    ((KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  unfold Keyword.forMirrodin KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- Keyword-tag matching for `For Mirrodin!` (`"with for Mirrodin!"` / `"without for Mirrodin!"`). -/
theorem matchesTag_forMirrodin :
    Keyword.forMirrodin.matchesTag (.simple (.mechanic .forMirrodin)) = true := rfl

/-- CR 702.163a: `TokenSpec.forMirrodinRebel` defines an exact 2/2 red Rebel creature token
with no printed keywords, abilities, or override name. -/
theorem forMirrodinRebel_spec :
    TokenSpec.forMirrodinRebel = .custom {
      name? := none
      supertypes := #[]
      types := #[.creature]
      subtypes := #[.rebel]
      colors := ColorSet.singleton .red
      power? := some (.const 2)
      toughness? := some (.const 2)
      keywords := #[]
      abilities := #[] } := rfl

/-- CR 702.163: `MechanicKeyword.ofName?` matches `"for mirrodin!"` / `"for Mirrodin!"`
and strictly rejects `"for mirrodin"` without its trailing `!`. -/
theorem forMirrodin_ofName_strict :
    MechanicKeyword.ofName? "for mirrodin!" = some .forMirrodin ∧
    MechanicKeyword.ofName? "for Mirrodin!" = some .forMirrodin ∧
    MechanicKeyword.ofName? "for mirrodin" = none :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.107a: Outlast is non-cumulative under `KeywordAbility.merge` (matching `equip`,
`cycling`, `unearth`, and `encore`: identical costs deduplicate while distinct costs stay separate). -/
theorem outlast_not_isCumulative (c : CostSpec) :
    (KeywordAbility.outlast c).isCumulative = false := rfl

/-- CR 702.107a: Outlast `[cost]` expands purely to its sorcery-speed `[Cost], {T}` activated
ability putting a `+1/+1` counter on this creature, with no triggered, static, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_outlast_activated (c : CostSpec) :
    (KeywordAbility.expand (.outlast c)).activatedAbilities = #[ActivatedAbility.outlastAbility c] ∧
    (KeywordAbility.expand (.outlast c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.outlast c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.outlast c)).specialActions = #[] ∧
    (KeywordAbility.expand (.outlast c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.outlast c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.outlast c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.107a / 302.6 / 307.5: Every `outlastAbility` is a non-modal, untargeted, battlefield
sorcery-speed activated ability tagged `.outlast` whose activation cost always includes `{T}`. -/
theorem outlastAbility_properties (c : CostSpec) :
    (ActivatedAbility.outlastAbility c).timing = .sorcery ∧
    (ActivatedAbility.outlastAbility c).isSorcerySpeed = true ∧
    (ActivatedAbility.outlastAbility c).activeZones = #[.battlefield] ∧
    (ActivatedAbility.outlastAbility c).isOutlast = true ∧
    (ActivatedAbility.outlastAbility c).isModal = false ∧
    (ActivatedAbility.outlastAbility c).effect.targets = {} ∧
    (ActivatedAbility.outlastAbility c).cost.tap = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp [ActivatedAbility.outlastAbility, ActivatedAbility.isModal, ActivatedAbility.modalSpec?,
      Effect.modalSpec?, Instruction.modalSpec?]
  · simp [ActivatedAbility.outlastAbility, CostSpec.tap, CostSpec.append, CostSpec.tapOnly,
      CostSpec.ofItem]

/-- Keyword-tag matching for `Outlast [cost]` (`"with outlast"` / `"without outlast"`). -/
theorem matchesTag_outlast (c : CostSpec) :
    (KeywordAbility.outlast c).matchesTag (.param .outlast) = true := rfl

/-- `KeywordAbility.outlast` uses rank `153`, strictly above `cumulativeUpkeep` (`152`) and every
`CountedKeyword` rank (`118 + offset < 150`). -/
theorem outlast_displayOrder_disjoint (c c' : CostSpec) (k : CountedKeyword) (n : Nat) :
    (KeywordAbility.outlast c).displayOrder = 153 ∧
    (KeywordAbility.cumulativeUpkeep c').displayOrder < (KeywordAbility.outlast c).displayOrder ∧
    (KeywordAbility.counted k n).displayOrder < (KeywordAbility.outlast c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 702.77a: Reinforce is non-cumulative under `KeywordAbility.merge` (matching `equip`,
`cycling`, `unearth`, `encore`, and `outlast`: identical `(count?, cost)` pairs deduplicate
while distinct pairs stay separate). -/
theorem reinforce_not_isCumulative (n? : Option Nat) (c : CostSpec) :
    (KeywordAbility.reinforce n? c).isCumulative = false := rfl

/-- CR 702.77a–b: `Reinforce N/X—[cost]` expands purely to its hand-zone instant-speed activated
ability `"[Cost], Discard this card: Put N/X +1/+1 counters on target creature."`, with no
triggered, static, special-action, additional-cost, alternative-cost, or spell-instruction
components. -/
theorem expand_reinforce_activated (n? : Option Nat) (c : CostSpec) :
    (KeywordAbility.expand (.reinforce n? c)).activatedAbilities = #[ActivatedAbility.reinforceAbility n? c] ∧
    (KeywordAbility.expand (.reinforce n? c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.reinforce n? c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.reinforce n? c)).specialActions = #[] ∧
    (KeywordAbility.expand (.reinforce n? c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.reinforce n? c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.reinforce n? c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.77a–b / 605.1a: Every `reinforceAbility` is a non-modal, non-mana, non-cycling,
hand-zone instant-speed activated ability targeting a creature (`TargetSpec.creature`), tagged
`.reinforce n?`, whose activation cost always includes discarding this card from hand. -/
theorem reinforceAbility_properties (n? : Option Nat) (c : CostSpec) :
    (ActivatedAbility.reinforceAbility n? c).timing = .instant ∧
    (ActivatedAbility.reinforceAbility n? c).isSorcerySpeed = false ∧
    (ActivatedAbility.reinforceAbility n? c).activeZones = #[.hand] ∧
    (ActivatedAbility.reinforceAbility n? c).isFromHand = true ∧
    (ActivatedAbility.reinforceAbility n? c).isReinforce = true ∧
    (ActivatedAbility.reinforceAbility n? c).isCycling = false ∧
    (ActivatedAbility.reinforceAbility n? c).isModal = false ∧
    (ActivatedAbility.reinforceAbility n? c).isManaAbility = false ∧
    (ActivatedAbility.reinforceAbility n? c).effect.targets = TargetSpec.creature ∧
    (ActivatedAbility.reinforceAbility n? c).cost.discardSource = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · cases n? <;> simp [ActivatedAbility.reinforceAbility, ActivatedAbility.isFromHand,
      show (ZoneKind.hand == ZoneKind.hand) = true from rfl]
  · cases n? <;> simp [ActivatedAbility.reinforceAbility, ActivatedAbility.isCycling]
  · cases n? <;> simp [ActivatedAbility.reinforceAbility, ActivatedAbility.isModal,
      ActivatedAbility.modalSpec?, Effect.modalSpec?, Instruction.modalSpec?]
  · cases n? <;> simp [ActivatedAbility.reinforceAbility, ActivatedAbility.isManaAbility,
      ActivatedAbility.allModes, ActivatedAbility.modalSpec?, Effect.modalSpec?,
      Instruction.modalSpec?, Effect.targetSpec, TargetSpec.isEmpty, TargetSpec.creature,
      TargetSpec.ofDomain, TargetSpec.single]
  · cases n? <;> simp [ActivatedAbility.reinforceAbility, CostSpec.discardSource,
      CostSpec.append, CostSpec.ofItem]

/-- Keyword-tag matching and canonical Oracle name for `Reinforce N/X—[cost]`
(`"with reinforce"` / `"without reinforce"`). -/
theorem matchesTag_reinforce (n? : Option Nat) (c : CostSpec) :
    (KeywordAbility.reinforce n? c).matchesTag (.param .reinforce) = true ∧
    ParamKeywordTag.reinforce.oracleName = "reinforce" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.reinforce` uses rank `157`, strictly above `blitz` (`156`), `ninjutsu` (`155`),
`warp` (`154`), `outlast` (`153`), `cumulativeUpkeep` (`152`), and every `CountedKeyword` rank
(`118 + offset < 150`). -/
theorem reinforce_displayOrder_disjoint (n? : Option Nat) (m : Nat) (c c' : CostSpec) (k : CountedKeyword) :
    (KeywordAbility.reinforce n? c).displayOrder = 157 ∧
    (KeywordAbility.blitz c').displayOrder < (KeywordAbility.reinforce n? c).displayOrder ∧
    (KeywordAbility.ninjutsu c').displayOrder < (KeywordAbility.reinforce n? c).displayOrder ∧
    (KeywordAbility.warp c').displayOrder < (KeywordAbility.reinforce n? c).displayOrder ∧
    (KeywordAbility.outlast c').displayOrder < (KeywordAbility.reinforce n? c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.reinforce n? c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Reinforce N/X—[cost]`. -/
theorem grantedKeyword?_ne_reinforce (k : CounterKind) (n? : Option Nat) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.reinforce n? c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.reinforce n? c) rfl

/-- CR 702.71a: Transfigure is non-cumulative under `KeywordAbility.merge` (matching `equip`,
`cycling`, `unearth`, `encore`, `outlast`, and `reinforce`: identical costs deduplicate while
distinct costs stay separate). -/
theorem transfigure_not_isCumulative (c : CostSpec) :
    (KeywordAbility.transfigure c).isCumulative = false := rfl

/-- CR 702.71a: `Transfigure [cost]` expands purely to its battlefield sorcery-speed activated
ability `"[Cost], Sacrifice this permanent: Search your library for a creature card with the same
mana value as this permanent and put it onto the battlefield. Then shuffle. Activate only as a
sorcery."`, with no triggered, static, special-action, additional-cost, alternative-cost, or
spell-instruction components. -/
theorem expand_transfigure_activated (c : CostSpec) :
    (KeywordAbility.expand (.transfigure c)).activatedAbilities = #[ActivatedAbility.transfigureAbility c] ∧
    (KeywordAbility.expand (.transfigure c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.transfigure c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.transfigure c)).specialActions = #[] ∧
    (KeywordAbility.expand (.transfigure c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.transfigure c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.transfigure c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.71a / 307.5 / 605.1a: Every `transfigureAbility` is a non-modal, non-mana, untargeted,
battlefield sorcery-speed activated ability tagged `.transfigure` whose activation cost always
includes sacrificing this permanent. -/
theorem transfigureAbility_properties (c : CostSpec) :
    (ActivatedAbility.transfigureAbility c).timing = .sorcery ∧
    (ActivatedAbility.transfigureAbility c).isSorcerySpeed = true ∧
    (ActivatedAbility.transfigureAbility c).activeZones = #[.battlefield] ∧
    (ActivatedAbility.transfigureAbility c).isTransfigure = true ∧
    (ActivatedAbility.transfigureAbility c).isModal = false ∧
    (ActivatedAbility.transfigureAbility c).isManaAbility = false ∧
    (ActivatedAbility.transfigureAbility c).effect.targets = {} ∧
    (ActivatedAbility.transfigureAbility c).cost.sacrificeSource = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · simp [ActivatedAbility.transfigureAbility, ActivatedAbility.isModal,
      ActivatedAbility.modalSpec?, Effect.modalSpec?, Instruction.modalSpec?]
  · simp only [ActivatedAbility.isManaAbility, ActivatedAbility.allModes, ActivatedAbility.modalSpec?,
      ActivatedAbility.transfigureAbility, Effect.modalSpec?, Instruction.modalSpec?,
      Effect.movesToOrFromLibrary, List.any_toArray, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_true']
    right
    exact Instruction.movesToOrFromLibrary_searchLibrary _
      (by simp [ZoneSetSpec.libraryOf, ZoneSetSpec.ofPlayer]; rfl)
  · simp [ActivatedAbility.transfigureAbility, CostSpec.sacrificeSource,
      CostSpec.append, CostSpec.ofItem]

/-- Keyword-tag matching and canonical Oracle name for `Transfigure [cost]`
(`"with transfigure"` / `"without transfigure"`). -/
theorem matchesTag_transfigure (c : CostSpec) :
    (KeywordAbility.transfigure c).matchesTag (.param .transfigure) = true ∧
    ParamKeywordTag.transfigure.oracleName = "transfigure" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.transfigure` uses rank `161`, strictly above `spectacle` (`160`), `dash` (`159`),
`commanderNinjutsu` (`158`), `reinforce` (`157`), `blitz` (`156`), `ninjutsu` (`155`), `warp` (`154`),
`outlast` (`153`), `cumulativeUpkeep` (`152`), and every `CountedKeyword` rank (`118 + offset < 150`). -/
theorem transfigure_displayOrder_disjoint (n? : Option Nat) (m : Nat) (c c' : CostSpec) (k : CountedKeyword) :
    (KeywordAbility.transfigure c).displayOrder = 161 ∧
    (KeywordAbility.spectacle c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.dash c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.commanderNinjutsu c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.reinforce n? c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.blitz c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.ninjutsu c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.warp c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.outlast c').displayOrder < (KeywordAbility.transfigure c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.transfigure c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Transfigure [cost]`. -/
theorem grantedKeyword?_ne_transfigure (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.transfigure c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.transfigure c) rfl

/-- CR 702.53a: Transmute is non-cumulative under `KeywordAbility.merge` (matching `equip`,
`cycling`, `unearth`, `encore`, `outlast`, `reinforce`, and `transfigure`: identical costs
deduplicate while distinct costs stay separate). -/
theorem transmute_not_isCumulative (c : CostSpec) :
    (KeywordAbility.transmute c).isCumulative = false := rfl

/-- CR 702.53a–b: `Transmute [cost]` expands purely to its hand-zone sorcery-speed activated
ability `"[Cost], Discard this card: Search your library for a card with the same mana value as
the discarded card, reveal that card, and put it into your hand. Then shuffle your library.
Activate only as a sorcery."`, with no triggered, static, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_transmute_activated (c : CostSpec) :
    (KeywordAbility.expand (.transmute c)).activatedAbilities = #[ActivatedAbility.transmuteAbility c] ∧
    (KeywordAbility.expand (.transmute c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.transmute c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.transmute c)).specialActions = #[] ∧
    (KeywordAbility.expand (.transmute c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.transmute c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.transmute c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.53a–b / 307.5 / 605.1a / 702.29: Every `transmuteAbility` is a non-modal, non-mana,
non-cycling, untargeted, hand-zone sorcery-speed activated ability tagged `.transmute` whose
activation cost always includes discarding this card from hand. -/
theorem transmuteAbility_properties (c : CostSpec) :
    (ActivatedAbility.transmuteAbility c).timing = .sorcery ∧
    (ActivatedAbility.transmuteAbility c).isSorcerySpeed = true ∧
    (ActivatedAbility.transmuteAbility c).activeZones = #[.hand] ∧
    (ActivatedAbility.transmuteAbility c).isFromHand = true ∧
    (ActivatedAbility.transmuteAbility c).isTransmute = true ∧
    (ActivatedAbility.transmuteAbility c).isCycling = false ∧
    (ActivatedAbility.transmuteAbility c).isModal = false ∧
    (ActivatedAbility.transmuteAbility c).isManaAbility = false ∧
    (ActivatedAbility.transmuteAbility c).effect.targets = {} ∧
    (ActivatedAbility.transmuteAbility c).cost.discardSource = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · simp [ActivatedAbility.transmuteAbility, ActivatedAbility.isFromHand,
      show (ZoneKind.hand == ZoneKind.hand) = true from rfl]
  · simp [ActivatedAbility.transmuteAbility, ActivatedAbility.isModal,
      ActivatedAbility.modalSpec?, Effect.modalSpec?, Instruction.modalSpec?]
  · simp only [ActivatedAbility.isManaAbility, ActivatedAbility.allModes, ActivatedAbility.modalSpec?,
      ActivatedAbility.transmuteAbility, Effect.modalSpec?, Instruction.modalSpec?,
      Effect.movesToOrFromLibrary, List.any_toArray, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_true']
    right
    exact Instruction.movesToOrFromLibrary_searchLibrary _
      (by simp [ZoneSetSpec.libraryOf, ZoneSetSpec.ofPlayer]; rfl)
  · simp [ActivatedAbility.transmuteAbility, CostSpec.discardSource,
      CostSpec.append, CostSpec.ofItem]

/-- Keyword-tag matching and canonical Oracle name for `Transmute [cost]`
(`"with transmute"` / `"without transmute"`). -/
theorem matchesTag_transmute (c : CostSpec) :
    (KeywordAbility.transmute c).matchesTag (.param .transmute) = true ∧
    ParamKeywordTag.transmute.oracleName = "transmute" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.transmute` uses rank `162`, strictly above `transfigure` (`161`), `spectacle`
(`160`), `dash` (`159`), `commanderNinjutsu` (`158`), `reinforce` (`157`), `blitz` (`156`),
`ninjutsu` (`155`), `warp` (`154`), `outlast` (`153`), `cumulativeUpkeep` (`152`), and every
`CountedKeyword` rank (`118 + offset < 150`). -/
theorem transmute_displayOrder_disjoint (n? : Option Nat) (m : Nat) (c c' : CostSpec) (k : CountedKeyword) :
    (KeywordAbility.transmute c).displayOrder = 162 ∧
    (KeywordAbility.transfigure c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.spectacle c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.dash c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.commanderNinjutsu c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.reinforce n? c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.blitz c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.ninjutsu c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.warp c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.outlast c').displayOrder < (KeywordAbility.transmute c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.transmute c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Transmute [cost]`. -/
theorem grantedKeyword?_ne_transmute (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.transmute c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.transmute c) rfl

/-- CR 702.97a / 113.2c: Scavenge is non-cumulative under `KeywordAbility.merge` (matching `equip`,
`cycling`, `unearth`, `encore`, `embalm`, `eternalize`, `outlast`, `reinforce`, `transfigure`, and
`transmute`: identical costs deduplicate while distinct costs stay separate). -/
theorem scavenge_not_isCumulative (c : CostSpec) :
    (KeywordAbility.scavenge c).isCumulative = false := rfl

/-- CR 702.97a: `Scavenge [cost]` expands purely to its graveyard-zone sorcery-speed activated
ability `"[Cost], Exile this card from your graveyard: Put a number of +1/+1 counters equal to the
power of the card you exiled on target creature. Activate only as a sorcery."`, with no triggered,
static, special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_scavenge_activated (c : CostSpec) :
    (KeywordAbility.expand (.scavenge c)).activatedAbilities = #[ActivatedAbility.scavengeAbility c] ∧
    (KeywordAbility.expand (.scavenge c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.scavenge c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.scavenge c)).specialActions = #[] ∧
    (KeywordAbility.expand (.scavenge c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.scavenge c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.scavenge c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.97a / 307.5 / 605.1a: Every `scavengeAbility` is a non-modal, non-mana, targeted,
graveyard-zone sorcery-speed activated ability tagged `.scavenge` whose activation cost always
includes exiling this card from its owner's graveyard. -/
theorem scavengeAbility_properties (c : CostSpec) :
    (ActivatedAbility.scavengeAbility c).timing = .sorcery ∧
    (ActivatedAbility.scavengeAbility c).isSorcerySpeed = true ∧
    (ActivatedAbility.scavengeAbility c).activeZones = #[.graveyard] ∧
    (ActivatedAbility.scavengeAbility c).isFromGraveyard = true ∧
    (ActivatedAbility.scavengeAbility c).isScavenge = true ∧
    (ActivatedAbility.scavengeAbility c).isModal = false ∧
    (ActivatedAbility.scavengeAbility c).isManaAbility = false ∧
    (ActivatedAbility.scavengeAbility c).effect.targets = TargetSpec.creature ∧
    (ActivatedAbility.scavengeAbility c).cost.exileSourceFromGraveyard = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, ?_⟩
  · simp [ActivatedAbility.scavengeAbility, ActivatedAbility.isFromGraveyard,
      show (ZoneKind.graveyard == ZoneKind.graveyard) = true from rfl]
  · simp [ActivatedAbility.scavengeAbility, ActivatedAbility.isModal,
      ActivatedAbility.modalSpec?, Effect.modalSpec?, Instruction.modalSpec?]
  · simp [ActivatedAbility.isManaAbility, ActivatedAbility.allModes, ActivatedAbility.modalSpec?,
      ActivatedAbility.scavengeAbility, Effect.modalSpec?, Instruction.modalSpec?,
      Effect.targetSpec, TargetSpec.isEmpty, TargetSpec.creature, TargetSpec.ofDomain,
      TargetSpec.single]
  · simp [ActivatedAbility.scavengeAbility, CostSpec.exileSourceFromGraveyard,
      CostSpec.append, CostSpec.ofItem, ZoneSetSpec.yourGraveyard,
      show (ZoneKind.graveyard == ZoneKind.graveyard) = true from rfl]

/-- Keyword-tag matching and canonical Oracle name for `Scavenge [cost]`
(CR 702.97a: `"with scavenge"` / `"without scavenge"`). -/
theorem matchesTag_scavenge (c : CostSpec) :
    (KeywordAbility.scavenge c).matchesTag (.param .scavenge) = true ∧
    ParamKeywordTag.scavenge.oracleName = "scavenge" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.scavenge` uses rank `172`, strictly above `levelUp` (`171`), `freerunning`
(`170`), `transmute` (`162`), `embalm` (`165`), `eternalize` (`164`), and every `CountedKeyword`
rank (`118 + offset < 150`). -/
theorem scavenge_displayOrder_disjoint (m : Nat) (c c' : CostSpec) (k : CountedKeyword) :
    (KeywordAbility.scavenge c).displayOrder = 172 ∧
    (KeywordAbility.levelUp c').displayOrder < (KeywordAbility.scavenge c).displayOrder ∧
    (KeywordAbility.freerunning c').displayOrder < (KeywordAbility.scavenge c).displayOrder ∧
    (KeywordAbility.embalm c').displayOrder < (KeywordAbility.scavenge c).displayOrder ∧
    (KeywordAbility.eternalize c').displayOrder < (KeywordAbility.scavenge c).displayOrder ∧
    (KeywordAbility.transmute c').displayOrder < (KeywordAbility.scavenge c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.scavenge c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Scavenge [cost]`. -/
theorem grantedKeyword?_ne_scavenge (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.scavenge c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.scavenge c) rfl

/-- Keyword-tag matching and canonical Oracle name for `Freerunning [cost]`
(CR 702.173a: `"with freerunning"` / `"without freerunning"`). -/
theorem matchesTag_freerunning (c : CostSpec) :
    (KeywordAbility.freerunning c).matchesTag (.param .freerunning) = true ∧
    ParamKeywordTag.freerunning.oracleName = "freerunning" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.freerunning` uses rank `170`, strictly above `splice` (`169`), `spectacle`
(`160`), and every `CountedKeyword` rank (`118 + offset < 150`). -/
theorem freerunning_displayOrder_disjoint (sub : CardSubtype) (m : Nat) (c c' : CostSpec)
    (k : CountedKeyword) :
    (KeywordAbility.freerunning c).displayOrder = 170 ∧
    (KeywordAbility.splice sub c').displayOrder < (KeywordAbility.freerunning c).displayOrder ∧
    (KeywordAbility.spectacle c').displayOrder < (KeywordAbility.freerunning c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.freerunning c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Freerunning [cost]`. -/
theorem grantedKeyword?_ne_freerunning (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.freerunning c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.freerunning c) rfl

/-- CR 702.173a: `Freerunning [cost]` expands purely to a single stack alternative casting cost
(with no static, triggered, activated, special-action, additional-cost, or spell-instruction
components) and its `KeywordAbility.expand` alternative cost carries `cost` and `.freerunning`. -/
theorem expand_freerunning (c : CostSpec) :
    (KeywordAbility.expand (.freerunning c)).alternativeCosts.size = 1 ∧
    (KeywordAbility.expand (.freerunning c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.freerunning c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.freerunning c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.freerunning c)).specialActions = #[] ∧
    (KeywordAbility.expand (.freerunning c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.freerunning c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Surge [cost]`
(CR 702.117a: `"with surge"` / `"without surge"`). -/
theorem matchesTag_surge (c : CostSpec) :
    (KeywordAbility.surge c).matchesTag (.param .surge) = true ∧
    ParamKeywordTag.surge.oracleName = "surge" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.surge` uses rank `173`, strictly above `scavenge` (`172`), `freerunning`
(`170`), `spectacle` (`160`), and every `CountedKeyword` rank (`118 + offset < 150`). -/
theorem surge_displayOrder_disjoint (m : Nat) (c c' : CostSpec)
    (k : CountedKeyword) :
    (KeywordAbility.surge c).displayOrder = 173 ∧
    (KeywordAbility.scavenge c').displayOrder < (KeywordAbility.surge c).displayOrder ∧
    (KeywordAbility.freerunning c').displayOrder < (KeywordAbility.surge c).displayOrder ∧
    (KeywordAbility.spectacle c').displayOrder < (KeywordAbility.surge c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.surge c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Surge [cost]`. -/
theorem grantedKeyword?_ne_surge (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.surge c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.surge c) rfl

/-- CR 702.117a: `Surge [cost]` expands purely to a single stack alternative casting cost
(with no static, triggered, activated, special-action, additional-cost, or spell-instruction
components) and its `KeywordAbility.expand` alternative cost carries `cost` and `.surge`. -/
theorem expand_surge (c : CostSpec) :
    (KeywordAbility.expand (.surge c)).alternativeCosts.size = 1 ∧
    (KeywordAbility.expand (.surge c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.surge c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.surge c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.surge c)).specialActions = #[] ∧
    (KeywordAbility.expand (.surge c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.surge c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Prowl [cost]`
(CR 702.76a: `"with prowl"` / `"without prowl"`). -/
theorem matchesTag_prowl (c : CostSpec) :
    (KeywordAbility.prowl c).matchesTag (.param .prowl) = true ∧
    ParamKeywordTag.prowl.oracleName = "prowl" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.prowl` uses rank `175`, strictly above `offspring` (`174`), `surge` (`173`),
`scavenge` (`172`), `freerunning` (`170`), `spectacle` (`160`), and every `CountedKeyword` rank
(`118 + offset < 150`). -/
theorem prowl_displayOrder_disjoint (m : Nat) (c c' : CostSpec)
    (k : CountedKeyword) :
    (KeywordAbility.prowl c).displayOrder = 175 ∧
    (KeywordAbility.offspring c').displayOrder < (KeywordAbility.prowl c).displayOrder ∧
    (KeywordAbility.surge c').displayOrder < (KeywordAbility.prowl c).displayOrder ∧
    (KeywordAbility.scavenge c').displayOrder < (KeywordAbility.prowl c).displayOrder ∧
    (KeywordAbility.freerunning c').displayOrder < (KeywordAbility.prowl c).displayOrder ∧
    (KeywordAbility.spectacle c').displayOrder < (KeywordAbility.prowl c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.prowl c).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Prowl [cost]`. -/
theorem grantedKeyword?_ne_prowl (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (.prowl c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.prowl c) rfl

/-- CR 702.76a: `Prowl [cost]` expands purely to a single stack alternative casting cost
(with no static, triggered, activated, special-action, additional-cost, or spell-instruction
components) and its `KeywordAbility.expand` alternative cost carries `cost` and `.prowl`. -/
theorem expand_prowl (c : CostSpec) :
    (KeywordAbility.expand (.prowl c)).alternativeCosts.size = 1 ∧
    (KeywordAbility.expand (.prowl c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.prowl c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.prowl c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.prowl c)).specialActions = #[] ∧
    (KeywordAbility.expand (.prowl c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.prowl c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Emerge [cost]` and
`Emerge from [quality] [cost]` (CR 702.119a–b: `"with emerge"` / `"without emerge"`). -/
theorem matchesTag_emerge (c : CostSpec) (q? : Option ObjectPred) :
    (KeywordAbility.emerge c q?).matchesTag (.param .emerge) = true ∧
    ParamKeywordTag.emerge.oracleName = "emerge" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.emerge` uses rank `167`, strictly between `madness` (`166`) and
`disturb` (`168`), strictly below `prowl` (`175`), and strictly above every
`CountedKeyword` rank (`118 + offset < 150`). -/
theorem emerge_displayOrder_disjoint (m : Nat) (c c' : CostSpec)
    (q? : Option ObjectPred) (k : CountedKeyword) :
    (KeywordAbility.emerge c q?).displayOrder = 167 ∧
    (KeywordAbility.madness c').displayOrder < (KeywordAbility.emerge c q?).displayOrder ∧
    (KeywordAbility.emerge c q?).displayOrder < (KeywordAbility.disturb c').displayOrder ∧
    (KeywordAbility.emerge c q?).displayOrder < (KeywordAbility.prowl c').displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (KeywordAbility.emerge c q?).displayOrder := by
  refine ⟨rfl, by simp [KeywordAbility.displayOrder], by simp [KeywordAbility.displayOrder],
    by simp [KeywordAbility.displayOrder], ?_⟩
  simp only [KeywordAbility.displayOrder]
  have hlt : k.displayOffset < 32 := by cases k <;> decide
  omega

/-- CR 122.1b: No keyword counter grants `Emerge [cost]` or `Emerge from [quality] [cost]`. -/
theorem grantedKeyword?_ne_emerge (k : CounterKind) (c : CostSpec) (q? : Option ObjectPred) :
    k.grantedKeyword? ≠ some (.emerge c q?) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (.emerge c q?) rfl

/-- CR 702.119a–b: `Emerge [cost]` and `Emerge from [quality] [cost]` expand purely to a
single stack alternative casting cost (with no static, triggered, activated, special-action,
additional-cost, or spell-instruction components). -/
theorem expand_emerge (c : CostSpec) (q? : Option ObjectPred) :
    (KeywordAbility.expand (.emerge c q?)).alternativeCosts.size = 1 ∧
    (KeywordAbility.expand (.emerge c q?)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.emerge c q?)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.emerge c q?)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.emerge c q?)).specialActions = #[] ∧
    (KeywordAbility.expand (.emerge c q?)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.emerge c q?)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.46b: Multiple instances of soulshift on the same permanent trigger separately. -/
theorem soulshift_isCumulative (n : Nat) :
    (KeywordAbility.counted .soulshift n).isCumulative = true := rfl

/-- CR 702.46b: Merging two soulshift instances retains both entries (even for identical `n`). -/
theorem merge_soulshift_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .soulshift n] #[.counted .soulshift m] =
      #[.counted .soulshift n, .counted .soulshift m] := rfl

/-- CR 702.46a: Soulshift `n` expands purely to its look-back dies triggered ability targeting a
Spirit card with mana value `n` or less in your graveyard and optionally returning it to its
owner's hand, with no static, activated, special-action, additional-cost, alternative-cost, or
spell-instruction components. -/
theorem expand_soulshift_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities = #[{
      word := .when
      pattern := TriggerPattern.thisDies
      effect := {
        targets := TargetSpec.ofDomain (.object .yourGraveyard (.all #[
          .hasSubtype (.literal .spirit),
          .stat .manaValue .le (.const (Int.ofNat n))]))
        body := .optional .you none
          (.moveZone (.target 0) (.hand .owner) .returnToHand {})
          .noop } }] ∧
    (KeywordAbility.expand (.counted .soulshift n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .soulshift n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.46a / 603.10a: Soulshift's dies trigger pattern IS a look-back trigger and is NOT
an attack trigger. -/
theorem expand_soulshift_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(true, false)] := by
  unfold KeywordAbility.expand; dsimp only; rw [array_map_singleton]
  simp only [TriggerPattern.thisDies, TriggerPattern.permanentDies,
    TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger,
    ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard,
    ZoneEndpointSpec.isBattlefieldOnly, ZoneEndpointSpec.isGraveyardOnly,
    ZoneEndpointSpec.isPublicOnly, ZoneEndpointSpec.targetsHandOrLibrary,
    Array.all_eq_not_any_not, ← Array.any_toList]
  rfl

/-- Keyword-tag matching for `Soulshift N` (`"with soulshift"` / `"without soulshift"`). -/
theorem matchesTag_soulshift (n : Nat) :
    (KeywordAbility.counted .soulshift n).matchesTag (.param (.counted .soulshift)) = true := rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Soulshift N` unchanged
because `"Spirit"` appears only in the CR 702.46a keyword definition, not in the rules text. -/
theorem soulshift_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .soulshift n) =
      .counted .soulshift n := by
  change (if tcs.isEmpty then KeywordAbility.counted .soulshift n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.soulshift) n) = _
  split <;> rfl

/-- CR 113.2c: Multiple instances of fading on the same permanent each function independently
(both the ETB fade-counter replacement and the upkeep trigger apply for each instance). -/
theorem fading_isCumulative (n : Nat) :
    (KeywordAbility.counted .fading n).isCumulative = true := rfl

/-- CR 113.2c: Merging two fading instances retains both entries (even for identical `n`). -/
theorem merge_fading_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .fading n] #[.counted .fading m] =
      #[.counted .fading n, .counted .fading m] := rfl

/-- CR 702.32a: `Fading 0` expands to its upkeep remove-or-sacrifice triggered ability with no
positive ETB fade-counter replacement and no activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_fading_zero :
    (KeywordAbility.expand (.counted .fading 0)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fading 0)).triggeredAbilities = #[{
      word := .at
      pattern := .stepBegins .upkeep (.player .you)
      effect := {
        body := .bind ⟨0⟩
          (.permanent (.modifyCounters (.remove (some .fade) (.exact (.const 1))) .this))
          (.ifCond (.not (.stepSucceeded ⟨0⟩))
            (.ifCond (.thisMatches (.controlledBy .you)) (Instruction.sacrifice .this) .noop)
            .noop) } }] ∧
    (KeywordAbility.expand (.counted .fading 0)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fading 0)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .fading 0)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .fading 0)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .fading 0)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.32a: `Fading N` (`N > 0`) expands to its ETB `N` fade-counter replacement static ability
and its upkeep remove-or-sacrifice triggered ability, with no activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_fading_pos (n : Nat) (hpos : 0 < n) :
    (KeywordAbility.expand (.counted .fading n)).staticAbilities =
      #[StaticAbility.entersWithCounters .fade (.const (Int.ofNat n))] ∧
    (KeywordAbility.expand (.counted .fading n)).triggeredAbilities = #[{
      word := .at
      pattern := .stepBegins .upkeep (.player .you)
      effect := {
        body := .bind ⟨0⟩
          (.permanent (.modifyCounters (.remove (some .fade) (.exact (.const 1))) .this))
          (.ifCond (.not (.stepSucceeded ⟨0⟩))
            (.ifCond (.thisMatches (.controlledBy .you)) (Instruction.sacrifice .this) .noop)
            .noop) } }] ∧
    (KeywordAbility.expand (.counted .fading n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fading n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .fading n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .fading n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .fading n)).spellInstructions = #[] := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold KeywordAbility.expand
  dsimp only
  simp [hpos]

/-- CR 702.32a / 603.4 / 603.10: Fading's upkeep trigger is NOT a look-back trigger, is NOT an
attack trigger, has NO intervening-if clause (unlike Vanishing CR 702.63a, so it still triggers
at 0 fade counters to sacrifice the permanent), and is active only on the battlefield. -/
theorem expand_fading_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .fading n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger,
        tr.interveningIf?.isNone, tr.activeZones == #[.battlefield]))) =
      #[(false, false, true, true)] := by
  unfold KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- Keyword-tag matching for `Fading N` (`"with fading"` / `"without fading"`). -/
theorem matchesTag_fading (n : Nat) :
    (KeywordAbility.counted .fading n).matchesTag (.param (.counted .fading)) = true := rfl

/-- CR 122.1b: A fade counter is not a keyword counter. -/
theorem grantedKeyword?_fade_none :
    CounterKind.fade.grantedKeyword? = none := rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Fading N` unchanged. -/
theorem fading_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .fading n) =
      .counted .fading n := by
  change (if tcs.isEmpty then KeywordAbility.counted .fading n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.fading) n) = _
  split <;> rfl

/-- CR 702.105b: Multiple instances of dethrone on the same creature trigger separately. -/
theorem dethrone_isCumulative :
    Keyword.dethrone.isCumulative = true := rfl

/-- CR 702.105b: Merging two dethrone instances retains both entries. -/
theorem merge_dethrone_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.dethrone] #[Keyword.dethrone] =
      #[Keyword.dethrone, Keyword.dethrone] := rfl

/-- CR 702.105a: Dethrone expands purely to its attack triggered ability putting a `+1/+1`
counter on this creature whenever it attacks the player with the most life or tied for most
life, with no static, activated, special-action, additional-cost, alternative-cost, or
spell-instruction components. -/
theorem expand_dethrone_triggered :
    (KeywordAbility.expand Keyword.dethrone).triggeredAbilities = #[{
      word := .whenever
      pattern := .attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife })
      effect := {
        body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) } }] ∧
    (KeywordAbility.expand Keyword.dethrone).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.dethrone).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.105a / 508.3a / 603.4 / 603.10: Dethrone's trigger is NOT a look-back trigger,
IS an attack trigger (doubled by attack-trigger doublers per CR 603.2d), has NO intervening-if
clause (so post-trigger life-total changes do not prevent resolution), and functions only on
the battlefield. -/
theorem expand_dethrone_pattern_flags :
    ((KeywordAbility.expand Keyword.dethrone).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger,
        tr.interveningIf?.isNone, tr.activeZones == #[.battlefield]))) =
      #[(false, true, true, true)] := by
  unfold Keyword.dethrone KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- Keyword-tag matching for `Dethrone` (`"with dethrone"` / `"without dethrone"`). -/
theorem matchesTag_dethrone :
    Keyword.dethrone.matchesTag (.simple (.mechanic .dethrone)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Dethrone`. -/
theorem grantedKeyword?_ne_dethrone (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.dethrone :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.dethrone rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Dethrone` unchanged. -/
theorem dethrone_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.dethrone = Keyword.dethrone := by
  change (if tcs.isEmpty then Keyword.dethrone else Keyword.dethrone) = Keyword.dethrone
  split <;> rfl

/-- CR 702.39b: Multiple instances of provoke on the same creature trigger separately. -/
theorem provoke_isCumulative :
    Keyword.provoke.isCumulative = true := rfl

/-- CR 702.39b: Merging two provoke instances retains both entries. -/
theorem merge_provoke_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.provoke] #[Keyword.provoke] =
      #[Keyword.provoke, Keyword.provoke] := rfl

/-- CR 702.39a: Provoke expands purely to its attack triggered ability `provokeTrigger`, with no
static, activated, special-action, additional-cost, alternative-cost, or spell-instruction
components. -/
theorem expand_provoke_triggered :
    (KeywordAbility.expand Keyword.provoke).triggeredAbilities = #[KeywordAbility.provokeTrigger] ∧
    (KeywordAbility.expand Keyword.provoke).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.provoke).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.provoke).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.provoke).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.provoke).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.provoke).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.39a / 508.3a / 603.4 / 603.10: Provoke's trigger is NOT a look-back trigger, IS an
attack trigger (doubled by attack-trigger doublers per CR 603.2d), has NO intervening-if clause,
targets one creature defending player controls, and functions only on the battlefield. -/
theorem expand_provoke_pattern_flags :
    ((KeywordAbility.expand Keyword.provoke).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger,
        tr.interveningIf?.isNone, tr.activeZones == #[.battlefield],
        tr.effect.targets.slots.size))) =
      #[(false, true, true, true, 1)] ∧
    KeywordAbility.provokeTrigger.effect.targets = TargetSpec.ofDomain KeywordAbility.provokeTargetDomain := by
  refine ⟨?_, rfl⟩
  unfold Keyword.provoke KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- Keyword-tag matching for `Provoke` (`"with provoke"` / `"without provoke"`). -/
theorem matchesTag_provoke :
    Keyword.provoke.matchesTag (.simple (.mechanic .provoke)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Provoke`. -/
theorem grantedKeyword?_ne_provoke (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.provoke :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.provoke rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Provoke` unchanged. -/
theorem provoke_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.provoke = Keyword.provoke := by
  change (if tcs.isEmpty then Keyword.provoke else Keyword.provoke) = Keyword.provoke
  split <;> rfl

/-- CR 702.123b: Multiple instances of fabricate on the same permanent trigger separately. -/
theorem fabricate_isCumulative (n : Nat) :
    (KeywordAbility.counted .fabricate n).isCumulative = true := rfl

/-- CR 702.123b: Merging two fabricate instances retains both entries (even for identical `n`). -/
theorem merge_fabricate_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .fabricate n] #[.counted .fabricate m] =
      #[.counted .fabricate n, .counted .fabricate m] := rfl

/-- CR 702.123a / 118.12: Fabricate `n` expands purely to its enters-the-battlefield triggered
ability whose optional counter placement is a CR 118.12 resolution cost (`CostItem.putCounters` on
`.self`), with "if you don't" fallback creating `n` `1/1` colorless Servo artifact creature tokens
and no static, activated, special-action, additional-cost, alternative-cost, or spell-instruction
components. -/
theorem expand_fabricate_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities = #[{
      word := .when
      pattern := TriggerPattern.thisEnters
      effect := {
        body := .optional .you
          (some (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) .plusOnePlusOne .self)))
          .noop
          (.create (.tokens .you (.const (Int.ofNat n)) TokenSpec.fabricateServo {})) } }] ∧
    (KeywordAbility.expand (.counted .fabricate n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.123a / 115.10a / 603.4 / 603.6a / 603.10: Fabricate's ETB trigger is NOT a look-back
trigger, is NOT an attack trigger (so attack-trigger-only doublers do not double it per CR 603.2d),
has NO intervening-if clause, has NO target slots (so it bypasses Shroud, Hexproof, and
Protection), and functions only on the battlefield. -/
theorem expand_fabricate_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger,
        tr.interveningIf?.isNone, tr.effect.targets.slots.isEmpty,
        tr.activeZones == #[.battlefield]))) =
      #[(false, false, true, true, true)] := by
  unfold KeywordAbility.expand; dsimp only; rw [array_map_singleton]; rfl

/-- Keyword-tag matching for `Fabricate N` (`"with fabricate"` / `"without fabricate"`). -/
theorem matchesTag_fabricate (n : Nat) :
    (KeywordAbility.counted .fabricate n).matchesTag (.param (.counted .fabricate)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Fabricate N`. -/
theorem grantedKeyword?_ne_fabricate (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (.counted .fabricate n) :=
  CounterKind.grantedKeyword?_ne_counted k .fabricate n

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Fabricate N` unchanged. -/
theorem fabricate_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .fabricate n) =
      .counted .fabricate n := by
  change (if tcs.isEmpty then KeywordAbility.counted .fabricate n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.fabricate) n) = _
  split <;> rfl

/-- CR 702.123a / 111.3: `TokenSpec.fabricateServo` is a `1/1` colorless Servo artifact creature
token with no supertypes, keywords, or abilities. -/
theorem fabricateServo_spec :
    TokenSpec.fabricateServo = .custom {
      name? := none
      supertypes := #[]
      types := #[.artifact, .creature]
      subtypes := #[.servo]
      colors := ColorSet.empty
      power? := some (.const 1)
      toughness? := some (.const 1)
      keywords := #[]
      abilities := #[]
    } := rfl

/-- CR 702.149b: Multiple instances of training on the same creature trigger separately. -/
theorem training_isCumulative :
    Keyword.training.isCumulative = true := rfl

/-- CR 702.149b: Merging two training instances retains both entries. -/
theorem merge_training_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.training] #[Keyword.training] =
      #[Keyword.training, Keyword.training] := rfl

/-- CR 702.149a / 702.149c: Training expands purely to its declare-attackers triggered ability
whenever this creature and at least one other creature with power greater than this creature's
power attack, putting a `+1/+1` counter on this creature via `PermanentOp.train` (which records
`PermanentEvent.trained` iff one or more `+1/+1` counters are placed), with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_training_triggered :
    (KeywordAbility.expand Keyword.training).triggeredAbilities = #[{
      word := .whenever
      pattern := .attacksWithGreaterPower (.sameAs .this)
      effect := {
        body := .permanent (.train .this) } }] ∧
    (KeywordAbility.expand Keyword.training).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.training).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.training).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.training).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.training).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.training).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.149a / 508.3a / 603.2d / 603.4 / 603.10 / 115.10a: Training's trigger is NOT a
look-back trigger, IS an attack trigger (so attack-trigger doublers double it per CR 603.2d),
has NO intervening-if clause (so power changes after declaration do not stop resolution), has
NO target slots (so it bypasses Shroud, Hexproof, and Protection), and functions only on the
battlefield. -/
theorem expand_training_pattern_flags :
    ((KeywordAbility.expand Keyword.training).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger,
        tr.interveningIf?.isNone, tr.effect.targets.slots.isEmpty,
        tr.activeZones == #[.battlefield]))) =
      #[(false, true, true, true, true)] := by
  unfold Keyword.training KeywordAbility.expand; dsimp only; rw [array_map_singleton]; decide

/-- CR 702.149c / 603.2d / 603.10: A `"when <subject> trains"` trigger pattern is neither a
look-back trigger nor an attack trigger (so attack-trigger-only doublers do not double it). -/
theorem trains_pattern_flags (subj : ObjectPred) :
    (TriggerPattern.trains subj).usesLookBack = false ∧
    (TriggerPattern.trains subj).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- Keyword-tag matching for `Training` (`"with training"` / `"without training"`). -/
theorem matchesTag_training :
    Keyword.training.matchesTag (.simple (.mechanic .training)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Training`. -/
theorem grantedKeyword?_ne_training (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.training :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.training rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Training` unchanged. -/
theorem training_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.training = Keyword.training := by
  change (if tcs.isEmpty then Keyword.training else Keyword.training) = Keyword.training
  split <;> rfl

/-- CR 702.54c: Multiple instances of `Bloodthirst N` on the same permanent apply separately. -/
theorem bloodthirst_isCumulative (n : Nat) :
    (KeywordAbility.counted .bloodthirst n).isCumulative = true := rfl

/-- CR 702.54b–c: Multiple instances of `Bloodthirst X` on the same permanent apply separately. -/
theorem bloodthirstX_isCumulative :
    Keyword.bloodthirstX.isCumulative = true := rfl

/-- CR 702.54c: Merging two `Bloodthirst N` instances retains both entries (even for identical `n`). -/
theorem merge_bloodthirst_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .bloodthirst n] #[.counted .bloodthirst m] =
      #[.counted .bloodthirst n, .counted .bloodthirst m] := rfl

/-- CR 702.54b–c: Merging two `Bloodthirst X` instances retains both entries. -/
theorem merge_bloodthirstX_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.bloodthirstX] #[Keyword.bloodthirstX] =
      #[Keyword.bloodthirstX, Keyword.bloodthirstX] := rfl

/-- CR 702.54a: `Bloodthirst N` is a direct ETB static replacement ability with empty
`KeywordAbility.expand`. -/
theorem expand_bloodthirst_empty (n : Nat) :
    KeywordAbility.expand (.counted .bloodthirst n) = ExpandedKeyword.empty := rfl

/-- CR 702.54b: `Bloodthirst X` is a direct ETB static replacement ability with empty
`KeywordAbility.expand`. -/
theorem expand_bloodthirstX_empty :
    KeywordAbility.expand Keyword.bloodthirstX = ExpandedKeyword.empty := rfl

/-- Keyword-tag matching for `Bloodthirst N` (`"with bloodthirst"` / `"without bloodthirst"`). -/
theorem matchesTag_bloodthirst (n : Nat) :
    (KeywordAbility.counted .bloodthirst n).matchesTag (.param (.counted .bloodthirst)) = true := rfl

/-- Keyword-tag matching for `Bloodthirst X` against generic `"with bloodthirst"` and exact
`"with bloodthirst X"`. -/
theorem matchesTag_bloodthirstX :
    Keyword.bloodthirstX.matchesTag (.param (.counted .bloodthirst)) = true ∧
    Keyword.bloodthirstX.matchesTag (.simple (.mechanic .bloodthirstX)) = true :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Bloodthirst N` or `Bloodthirst X`. -/
theorem grantedKeyword?_ne_bloodthirst (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (.counted .bloodthirst n) ∧
    k.grantedKeyword? ≠ some Keyword.bloodthirstX :=
  ⟨CounterKind.grantedKeyword?_ne_counted k .bloodthirst n,
   CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.bloodthirstX rfl⟩

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Bloodthirst N` unchanged. -/
theorem bloodthirst_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .bloodthirst n) =
      .counted .bloodthirst n := by
  change (if tcs.isEmpty then KeywordAbility.counted .bloodthirst n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.bloodthirst) n) = _
  split <;> rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Bloodthirst X` unchanged. -/
theorem bloodthirstX_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.bloodthirstX = Keyword.bloodthirstX := by
  change (if tcs.isEmpty then Keyword.bloodthirstX else Keyword.bloodthirstX) = Keyword.bloodthirstX
  split <;> rfl

/-- CR 702.64c: Multiple instances of `Absorb N` on the same object apply separately. -/
theorem absorb_isCumulative (n : Nat) :
    (KeywordAbility.counted .absorb n).isCumulative = true := rfl

/-- CR 702.64c: Merging two `Absorb` instances retains both entries (even for identical `n`). -/
theorem merge_absorb_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .absorb n] #[.counted .absorb m] =
      #[.counted .absorb n, .counted .absorb m] := rfl

/-- CR 702.64a,c: `absorbValues` preserves every `Absorb` instance and its amount in order. -/
theorem absorbValues_pair (n m : Nat) :
    KeywordAbility.absorbValues #[.counted .absorb n, .counted .absorb m] = #[n, m] := rfl

/-- CR 702.64a: `Absorb N` expands purely to its static damage-prevention replacement ability
`"If a source would deal damage to this creature, prevent N of that damage."`, with no triggered,
activated, special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_absorb_static (n : Nat) :
    (KeywordAbility.expand (.counted .absorb n)).staticAbilities = #[
      .replacement none (.preventDamage .self (some (.const (Int.ofNat n))))] ∧
    (KeywordAbility.expand (.counted .absorb n)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.counted .absorb n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .absorb n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .absorb n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .absorb n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .absorb n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching for `Absorb N` (`"with absorb"` / `"without absorb"`). -/
theorem matchesTag_absorb (n : Nat) :
    (KeywordAbility.counted .absorb n).matchesTag (.param (.counted .absorb)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Absorb N`. -/
theorem grantedKeyword?_ne_absorb (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (.counted .absorb n) :=
  CounterKind.grantedKeyword?_ne_counted k .absorb n

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Absorb N` unchanged. -/
theorem absorb_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .absorb n) =
      .counted .absorb n := by
  change (if tcs.isEmpty then KeywordAbility.counted .absorb n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.absorb) n) = _
  split <;> rfl

/-- CR 702.112c: Multiple instances of `Renown N` on the same creature trigger separately. -/
theorem renown_isCumulative (n : Nat) :
    (KeywordAbility.counted .renown n).isCumulative = true := rfl

/-- CR 702.112c: Merging two `Renown` instances retains both entries (even for identical `n`). -/
theorem merge_renown_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .renown n] #[.counted .renown m] =
      #[.counted .renown n, .counted .renown m] := rfl

/-- CR 702.112a,c: `renownValues` preserves every `Renown` instance and its amount in order. -/
theorem renownValues_pair (n m : Nat) :
    KeywordAbility.renownValues #[.counted .renown n, .counted .renown m] = #[n, m] := rfl

/-- CR 702.112a: `Renown N` expands purely to its combat-damage-to-a-player triggered ability
with intervening-if `"if it isn't renowned"` putting `N` `+1/+1` counters on it and making it
renowned, with no static, activated, special-action, additional-cost, alternative-cost, or
spell-instruction components. -/
theorem expand_renown_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .renown n)).triggeredAbilities = #[{
      word := .when
      pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
      grouping := .perPlayerInBatch
      interveningIf? := some (.not (Condition.thisMatches (.hasDesignation .renowned)))
      effect := {
        body := .seq #[
          .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this),
          .permanent (.setDesignation .this .renowned true)
        ] } }] ∧
    (KeywordAbility.expand (.counted .renown n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.112a / 603.10: Renown's combat-damage trigger pattern is not a look-back trigger
and is not an attack trigger. -/
theorem expand_renown_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .renown n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  unfold KeywordAbility.expand; dsimp only; rw [array_map_singleton]; rfl

/-- Keyword-tag matching for `Renown N` (`"with renown"` / `"without renown"`). -/
theorem matchesTag_renown (n : Nat) :
    (KeywordAbility.counted .renown n).matchesTag (.param (.counted .renown)) = true := rfl

/-- CR 122.1b: No keyword counter grants `Renown N`. -/
theorem grantedKeyword?_ne_renown (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (.counted .renown n) :=
  CounterKind.grantedKeyword?_ne_counted k .renown n

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Renown N` unchanged. -/
theorem renown_textChange_id (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .renown n) =
      .counted .renown n := by
  change (if tcs.isEmpty then KeywordAbility.counted .renown n
    else .counted (HasTextChange.applyTextChanges tcs CountedKeyword.renown) n) = _
  split <;> rfl

/-- CR 702.112b: `PermanentDesignation.renowned` projects to `PermanentDesignationTag.renowned`. -/
theorem renowned_designation_tag :
    PermanentDesignation.renowned.tag = .renowned := rfl

/-- CR 113.2c / 702.98a: Multiple instances of `Unleash` on the same permanent each offer an
independent optional `+1/+1` counter ETB replacement, so `Unleash` is cumulative. -/
theorem unleash_isCumulative :
    Keyword.unleash.isCumulative = true := rfl

/-- CR 113.2c / 702.98a: Merging two `Unleash` instances retains both entries. -/
theorem merge_unleash_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.unleash] #[Keyword.unleash] =
      #[Keyword.unleash, Keyword.unleash] := rfl

/-- CR 113.2c / 702.98a: `unleashCount` counts every `Unleash` instance in the keyword array. -/
theorem unleashCount_pair :
    KeywordAbility.unleashCount #[Keyword.unleash, Keyword.unleash] = 2 := rfl

/-- CR 702.98a: `Unleash` expands to its conditional `"This permanent can't block as long as it
has a +1/+1 counter on it."` static ability (with `hasCantBlock = false` since the restriction is
conditional on having a `+1/+1` counter, unlike Decayed), and has no triggered, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_unleash_static :
    (KeywordAbility.expand Keyword.unleash).staticAbilities = #[
      .ruleModifying
        (some (.cmp .ge (.counterCount (some .plusOnePlusOne) .this) (.const 1)))
        (.combat (.cantBlock .self none))] ∧
    (KeywordAbility.expand Keyword.unleash).hasCantBlock = false ∧
    (KeywordAbility.expand Keyword.unleash).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.unleash).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.unleash).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.unleash).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.unleash).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.unleash).spellInstructions = #[] :=
  ⟨rfl,
   by
     change ExpandedKeyword.hasCantBlock {
       staticAbilities := #[
         .ruleModifying
           (some (.cmp .ge (.counterCount (some .plusOnePlusOne) .this) (.const 1)))
           (.combat (.cantBlock .self none))] } = false
     simp [ExpandedKeyword.hasCantBlock, StaticAbility.anyRule,
       StaticAbility.anyRuleWithScope, RuleModification.flatten],
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Unleash`
(`"with unleash"` / `"without unleash"`). -/
theorem matchesTag_unleash :
    Keyword.unleash.matchesTag (.simple (.mechanic .unleash)) = true ∧
    MechanicKeyword.unleash.oracleName = "unleash" :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Unleash`. -/
theorem grantedKeyword?_ne_unleash (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.unleash :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.unleash rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Unleash` unchanged. -/
theorem unleash_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.unleash = Keyword.unleash := by
  change (if tcs.isEmpty then Keyword.unleash else Keyword.unleash) = Keyword.unleash
  split <;> rfl

/-- CR 400.7a–b / 702.98a: `Unleash` is a stack-transferable ETB keyword. -/
theorem isStackTransferableEtbKeyword_unleash :
    KeywordAbility.isStackTransferableEtbKeyword Keyword.unleash = true := rfl

/-! ### CR 702.156 (Ravenous) AST, Expansion & Helper Contracts -/

/-- CR 113.2c / 702.156a: Multiple instances of `Ravenous` on the same permanent each cause it
to enter with `X` `+1/+1` counters and each trigger separately to draw a card if `X` is 5 or more,
so `Ravenous` is cumulative and `KeywordAbility.merge` preserves multiplicity. -/
theorem ravenous_isCumulative :
    Keyword.ravenous.isCumulative = true ∧
    KeywordAbility.merge #[Keyword.ravenous] #[Keyword.ravenous] =
      #[Keyword.ravenous, Keyword.ravenous] :=
  ⟨rfl, rfl⟩

/-- CR 702.156a: `isRavenous`, `hasRavenous`, and `ravenousCount` count every `Ravenous` instance
in a keyword array. -/
theorem ravenous_helpers :
    KeywordAbility.isRavenous Keyword.ravenous = true ∧
    KeywordAbility.isRavenous Keyword.trample = false ∧
    KeywordAbility.hasRavenous #[] = false ∧
    KeywordAbility.hasRavenous #[Keyword.ravenous] = true ∧
    KeywordAbility.ravenousCount #[] = 0 ∧
    KeywordAbility.ravenousCount #[Keyword.ravenous, Keyword.trample, Keyword.ravenous] = 2 :=
  ⟨rfl, rfl, by simp [KeywordAbility.hasRavenous, KeywordAbility.hasSimple],
   by simp [KeywordAbility.hasRavenous, KeywordAbility.hasSimple, Keyword.ravenous]; rfl, rfl, rfl⟩

/-- CR 702.156a / 107.3m: `KeywordAbility.expand Keyword.ravenous` lowers to both its static
enters-with-`X`-`+1/+1`-counters replacement and its `"When this permanent enters, if X is 5 or
more, draw a card."` ETB triggered ability (pinned to `ValueExpr.spellChosenX .this`), with no
activated, special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_ravenous :
    (KeywordAbility.expand Keyword.ravenous).staticAbilities =
      #[StaticAbility.entersWithCounters .plusOnePlusOne .chosenX] ∧
    (KeywordAbility.expand Keyword.ravenous).triggeredAbilities = #[{
      word := .when
      pattern := .thisEnters
      interveningIf? := some (.cmp .ge (.spellChosenX .this) (.const 5))
      effect := { body := .player (.drawCards .you (.const 1)) } }] ∧
    (KeywordAbility.expand Keyword.ravenous).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.ravenous).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.ravenous).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.ravenous).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.ravenous).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Ravenous`
(`"with ravenous"` / `"without ravenous"`). -/
theorem matchesTag_ravenous :
    Keyword.ravenous.matchesTag (.simple (.mechanic .ravenous)) = true ∧
    MechanicKeyword.ravenous.oracleName = "ravenous" ∧
    MechanicKeyword.ofName? "ravenous" = some .ravenous :=
  ⟨rfl, rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Ravenous`. -/
theorem grantedKeyword?_ne_ravenous (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.ravenous :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.ravenous rfl

/-- CR 612.1 / 612.2 / 207.2a / 702.1: Text-changing effects leave `Ravenous` unchanged. -/
theorem ravenous_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.ravenous = Keyword.ravenous := by
  change (if tcs.isEmpty then Keyword.ravenous else Keyword.ravenous) = Keyword.ravenous
  split <;> rfl

/-- CR 400.7a–b / 702.156a: `Ravenous` is a stack-transferable ETB keyword. -/
theorem isStackTransferableEtbKeyword_ravenous :
    KeywordAbility.isStackTransferableEtbKeyword Keyword.ravenous = true := rfl

/-! ### CR 702.42 (Entwine) AST, Expansion & Cost-Helper Contracts -/

/-- CR 702.42a / 113.2c / 601.2b: Each `Entwine [cost]` instance is an independent optional
additional cost, so multiple instances (including identical ones) are cumulative under
`KeywordAbility.merge` and may be paid in any combination (`none`, one, or multiple). -/
theorem entwine_isCumulative (c : CostSpec) :
    (Keyword.entwine c).isCumulative = true ∧
    KeywordAbility.merge #[Keyword.entwine c] #[Keyword.entwine c] =
      #[Keyword.entwine c, Keyword.entwine c] :=
  ⟨rfl, rfl⟩

/-- CR 702.42a: `KeywordAbility.expand (.entwine c)` lowers exclusively to an optional
additional cost tagged `.entwine`, with no static, triggered, activated, special-action,
alternative-cost, or spell-instruction components. -/
theorem expand_entwine (c : CostSpec) :
    (KeywordAbility.expand (.entwine c)).additionalCosts =
      #[AdditionalCostSpec.opt c (some .entwine)] ∧
    (KeywordAbility.expand (.entwine c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.entwine c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.entwine c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.entwine c)).specialActions = #[] ∧
    (KeywordAbility.expand (.entwine c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.entwine c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.42a: `entwineCosts` and `hasEntwine` extract every `.entwine` cost from a keyword
array in order. -/
theorem entwineCosts_and_hasEntwine (c1 c2 : CostSpec) :
    KeywordAbility.entwineCosts #[] = #[] ∧
    KeywordAbility.hasEntwine #[] = false ∧
    KeywordAbility.entwineCosts #[.entwine c1] = #[c1] ∧
    KeywordAbility.hasEntwine #[.entwine c1] = true ∧
    KeywordAbility.entwineCosts #[.entwine c1, .entwine c2] = #[c1, c2] :=
  ⟨rfl, by simp [KeywordAbility.hasEntwine], rfl, by simp [KeywordAbility.hasEntwine], rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Entwine`
(`"with entwine"` / `"without entwine"` / `loseKeywords`). -/
theorem matchesTag_entwine (c : CostSpec) :
    (Keyword.entwine c).matchesTag (.param .entwine) = true ∧
    ParamKeywordTag.entwine.oracleName = "entwine" :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Entwine`. -/
theorem grantedKeyword?_ne_entwine (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.entwine c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.entwine c) rfl

/-- CR 107.3a / 702.42a: `CostSpec.containsX` detects `{X}` in mana, life, waterbend,
and object-count cost items. -/
theorem costSpec_containsX_entwine :
    (CostSpec.ofMana { symbols := #[.x] }).containsX = true ∧
    (CostSpec.ofItem (.payLife .chosenX)).containsX = true ∧
    (CostSpec.ofItem (.waterbend .chosenX)).containsX = true ∧
    (CostSpec.ofItem (.sacrifice (.count .chosenX) (.filter (.hasType .land)))).containsX = true ∧
    (CostSpec.ofItem (.blight .chosenX)).containsX = true ∧
    (CostSpec.ofGeneric 2).containsX = false := by
  simp [CostSpec.containsX, CostSpec.ofMana, CostSpec.ofItem, CostSpec.ofGeneric,
    CostItem.containsX, CostCountSpec.containsX, ValueExpr.usesChosenX,
    ManaCost.containsX, ManaCost.ofGeneric]

/-! ### CR 702.120 (Escalate) AST, Expansion & Cost-Helper Contracts -/

/-- CR 702.120a / 113.2c / 601.2f–h: Each `Escalate [cost]` instance is an independent static
additional cost per mode chosen beyond the first, so multiple instances (including identical
ones) are cumulative under `KeywordAbility.merge`. -/
theorem escalate_isCumulative (c : CostSpec) :
    (Keyword.escalate c).isCumulative = true ∧
    KeywordAbility.merge #[Keyword.escalate c] #[Keyword.escalate c] =
      #[Keyword.escalate c, Keyword.escalate c] :=
  ⟨rfl, rfl⟩

/-- CR 702.120a: `KeywordAbility.expand (.escalate c)` lowers exclusively to an optional
additional cost tagged `.escalate`, with no static, triggered, activated, special-action,
alternative-cost, or spell-instruction components. -/
theorem expand_escalate (c : CostSpec) :
    (KeywordAbility.expand (.escalate c)).additionalCosts =
      #[AdditionalCostSpec.opt c (some .escalate)] ∧
    (KeywordAbility.expand (.escalate c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.escalate c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.escalate c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.escalate c)).specialActions = #[] ∧
    (KeywordAbility.expand (.escalate c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.escalate c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.120a / 113.2c: `escalateCosts` and `hasEscalate` extract every `.escalate` cost from
a keyword array in order, preserving multiplicity. -/
theorem escalateCosts_and_hasEscalate (c1 c2 : CostSpec) :
    KeywordAbility.escalateCosts #[] = #[] ∧
    KeywordAbility.hasEscalate #[] = false ∧
    KeywordAbility.escalateCosts #[.escalate c1] = #[c1] ∧
    KeywordAbility.hasEscalate #[.escalate c1] = true ∧
    KeywordAbility.escalateCosts #[.escalate c1, .escalate c2] = #[c1, c2] :=
  ⟨rfl, by simp [KeywordAbility.hasEscalate], rfl, by simp [KeywordAbility.hasEscalate], rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Escalate`
(`"with escalate"` / `"without escalate"` / `loseKeywords`). -/
theorem matchesTag_escalate (c : CostSpec) :
    (Keyword.escalate c).matchesTag (.param .escalate) = true ∧
    ParamKeywordTag.escalate.oracleName = "escalate" :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Escalate`. -/
theorem grantedKeyword?_ne_escalate (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.escalate c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.escalate c) rfl

/-! ### CR 702.27 (Buyback) AST, Expansion & Cost-Helper Contracts -/

/-- CR 702.27a / 113.2c / 601.2b: Each `Buyback [cost]` instance is an independent optional
additional cost, so multiple instances (including identical ones) are cumulative under
`KeywordAbility.merge`. -/
theorem buyback_isCumulative (c : CostSpec) :
    (Keyword.buyback c).isCumulative = true ∧
    KeywordAbility.merge #[Keyword.buyback c] #[Keyword.buyback c] =
      #[Keyword.buyback c, Keyword.buyback c] :=
  ⟨rfl, rfl⟩

/-- CR 702.27a: `KeywordAbility.expand (.buyback c)` lowers exclusively to an optional
additional cost tagged `.buyback`, with no static, triggered, activated, special-action,
alternative-cost, or spell-instruction components. -/
theorem expand_buyback (c : CostSpec) :
    (KeywordAbility.expand (.buyback c)).additionalCosts =
      #[AdditionalCostSpec.opt c (some .buyback)] ∧
    (KeywordAbility.expand (.buyback c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.buyback c)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.buyback c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.buyback c)).specialActions = #[] ∧
    (KeywordAbility.expand (.buyback c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.buyback c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.27a / 113.2c: `buybackCosts` and `hasBuyback` extract every `.buyback` cost from
a keyword array in order, preserving multiplicity. -/
theorem buybackCosts_and_hasBuyback (c1 c2 : CostSpec) :
    KeywordAbility.buybackCosts #[] = #[] ∧
    KeywordAbility.hasBuyback #[] = false ∧
    KeywordAbility.buybackCosts #[.buyback c1] = #[c1] ∧
    KeywordAbility.hasBuyback #[.buyback c1] = true ∧
    KeywordAbility.buybackCosts #[.buyback c1, .buyback c2] = #[c1, c2] :=
  ⟨rfl, by simp [KeywordAbility.hasBuyback], rfl, by simp [KeywordAbility.hasBuyback, KeywordAbility.isBuyback], rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Buyback`
(`"with buyback"` / `"without buyback"` / `loseKeywords`). -/
theorem matchesTag_buyback (c : CostSpec) :
    (Keyword.buyback c).matchesTag (.param .buyback) = true ∧
    ParamKeywordTag.buyback.oracleName = "buyback" :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Buyback`. -/
theorem grantedKeyword?_ne_buyback (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.buyback c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.buyback c) rfl

/-! ### CR 702.59 (Recover) AST, Expansion & Helper Contracts -/

/-- CR 702.59a / 113.2c: Each `Recover [cost]` instance is an independent triggered ability,
so multiple instances (including identical ones) are cumulative under `KeywordAbility.merge`. -/
theorem recover_isCumulative (c : CostSpec) :
    (Keyword.recover c).isCumulative = true ∧
    KeywordAbility.merge #[Keyword.recover c] #[Keyword.recover c] =
      #[Keyword.recover c, Keyword.recover c] :=
  ⟨rfl, rfl⟩

/-- CR 702.59a: `KeywordAbility.expand (.recover c)` lowers exclusively to the single
graveyard-only triggered ability `KeywordAbility.recoverTrigger c`, with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_recover (c : CostSpec) :
    (KeywordAbility.expand (.recover c)).triggeredAbilities = #[KeywordAbility.recoverTrigger c] ∧
    (KeywordAbility.expand (.recover c)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.recover c)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.recover c)).specialActions = #[] ∧
    (KeywordAbility.expand (.recover c)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.recover c)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.recover c)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.59a / 113.2c: `recoverCosts` and `hasRecover` extract every `.recover` cost from
a keyword array in order, preserving multiplicity. -/
theorem recoverCosts_and_hasRecover (c1 c2 : CostSpec) :
    KeywordAbility.recoverCosts #[] = #[] ∧
    KeywordAbility.hasRecover #[] = false ∧
    KeywordAbility.recoverCosts #[.recover c1] = #[c1] ∧
    KeywordAbility.hasRecover #[.recover c1] = true ∧
    KeywordAbility.recoverCosts #[.recover c1, .recover c2] = #[c1, c2] :=
  ⟨rfl, by simp [KeywordAbility.hasRecover], rfl,
    by simp [KeywordAbility.hasRecover, KeywordAbility.isRecover], rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Recover`
(`"with recover"` / `"without recover"` / `loseKeywords`). -/
theorem matchesTag_recover (c : CostSpec) :
    (Keyword.recover c).matchesTag (.param .recover) = true ∧
    ParamKeywordTag.recover.oracleName = "recover" :=
  ⟨rfl, rfl⟩

/-- `KeywordAbility.recover` uses rank `181`, strictly above `cleave` (`180`), `plot` (`179`),
`buyback` (`176`), `scavenge` (`172`), and every `CountedKeyword` rank. -/
theorem recover_displayOrder_disjoint (m : Nat) (c c' : CostSpec) (k : CountedKeyword) :
    (Keyword.recover c).displayOrder = 181 ∧
    (Keyword.cleave c').displayOrder < (Keyword.recover c).displayOrder ∧
    (Keyword.plot c').displayOrder < (Keyword.recover c).displayOrder ∧
    (Keyword.buyback c').displayOrder < (Keyword.recover c).displayOrder ∧
    (Keyword.scavenge c').displayOrder < (Keyword.recover c).displayOrder ∧
    (KeywordAbility.counted k m).displayOrder < (Keyword.recover c).displayOrder := by
  refine ⟨rfl, by simp [Keyword.cleave, Keyword.recover, KeywordAbility.displayOrder],
    by simp [Keyword.plot, Keyword.recover, KeywordAbility.displayOrder],
    by simp [Keyword.buyback, Keyword.recover, KeywordAbility.displayOrder],
    by simp [Keyword.scavenge, Keyword.recover, KeywordAbility.displayOrder], ?_⟩
  cases k <;> simp [Keyword.recover, KeywordAbility.displayOrder, CountedKeyword.displayOffset]

/-- CR 122.1b: No keyword counter grants `Recover`. -/
theorem grantedKeyword?_ne_recover (k : CounterKind) (c : CostSpec) :
    k.grantedKeyword? ≠ some (Keyword.recover c) :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k (Keyword.recover c) rfl

/-! ### CR 702.38 (Amplify) AST, Expansion & Helper Contracts -/

/-- CR 702.38a–b / 113.2c: Each `Amplify N` instance is cumulative under `KeywordAbility.merge`
and transfers across the CR 400.7a–b stack-to-battlefield boundary. -/
theorem amplify_isCumulative (n m : Nat) :
    (Keyword.amplify n).isCumulative = true ∧
    KeywordAbility.merge #[Keyword.amplify n] #[Keyword.amplify m] =
      #[Keyword.amplify n, Keyword.amplify m] ∧
    KeywordAbility.isStackTransferableEtbKeyword (Keyword.amplify n) = true :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.38a: `KeywordAbility.expand (Keyword.amplify n)` lowers to `ExpandedKeyword.empty`
(Amplify is a static ETB replacement ability evaluated in `EtbReplacements.lean`). -/
theorem expand_amplify_empty (n : Nat) :
    KeywordAbility.expand (Keyword.amplify n) = ExpandedKeyword.empty := rfl

/-- CR 702.38a–b: `amplifyValues` and `hasAmplify` extract every `.counted .amplify n` value
(including `0`), preserving order and multiplicity. -/
theorem amplifyValues_and_hasAmplify (n m : Nat) :
    KeywordAbility.amplifyValues #[] = #[] ∧
    KeywordAbility.hasAmplify #[] = false ∧
    KeywordAbility.amplifyValues #[Keyword.amplify n] = #[n] ∧
    KeywordAbility.hasAmplify #[Keyword.amplify n] = true ∧
    KeywordAbility.amplifyValues #[Keyword.amplify n, Keyword.amplify m] = #[n, m] :=
  ⟨rfl, by simp [KeywordAbility.hasAmplify], rfl,
    by simp [KeywordAbility.hasAmplify, KeywordAbility.isAmplify, Keyword.amplify], rfl⟩

/-- Keyword-tag matching and canonical Oracle name for `Amplify`
(`"with amplify"` / `"without amplify"` / `loseKeywords`). -/
theorem matchesTag_amplify (n : Nat) :
    (Keyword.amplify n).matchesTag (.param (.counted .amplify)) = true ∧
    CountedKeyword.amplify.oracleName = "amplify" :=
  ⟨rfl, rfl⟩

/-- CR 122.1b: No keyword counter grants `Amplify N`. -/
theorem grantedKeyword?_ne_amplify (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (Keyword.amplify n) :=
  CounterKind.grantedKeyword?_ne_counted k .amplify n

end KeywordAbility

namespace CountedKeyword

theorem all_complete (c : CountedKeyword) : c ∈ CountedKeyword.all :=
  CountedKeyword.mem_all c

theorem all_nodup : CountedKeyword.all.Nodup := by
  decide

theorem ofOracle?_oracleName (c : CountedKeyword) :
    CountedKeyword.ofOracle? c.oracleName = some c := by
  cases c <;> rfl

/-- All `CountedKeyword.displayOffset` values stay strictly below the `KeywordAbility.foretell`
rank gap (`118 + offset < 150`). -/
theorem displayOffset_lt_foretell_gap (c : CountedKeyword) : c.displayOffset < 32 := by
  cases c <;> decide

private theorem all_getElem?_displayOffset (c : CountedKeyword) :
    CountedKeyword.all[c.displayOffset]? = some c := by
  cases c <;> rfl

theorem displayOffset_inj (a b : CountedKeyword) (h : a.displayOffset = b.displayOffset) :
    a = b := by
  have ha := all_getElem?_displayOffset a
  have hb := all_getElem?_displayOffset b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

end CountedKeyword

namespace MechanicKeyword

theorem all_complete (m : MechanicKeyword) : m ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all m

theorem all_nodup : MechanicKeyword.all.Nodup := by
  decide

theorem ofName?_oracleName (m : MechanicKeyword) :
    MechanicKeyword.ofName? m.oracleName = some m := by
  cases m <;> rfl

/-- All `MechanicKeyword.displayOffset` values stay strictly below the upper mechanic band
bound (`35 + offset < 80` for `< 45`, `140 + offset < 200` for `45 ≤ offset < 60`). -/
theorem displayOffset_lt_ward_gap (m : MechanicKeyword) : m.displayOffset < 60 := by
  cases m <;> decide

private theorem all_getElem?_displayOffset (m : MechanicKeyword) :
    MechanicKeyword.all[m.displayOffset]? = some m := by
  cases m <;> rfl

theorem displayOffset_inj (a b : MechanicKeyword) (h : a.displayOffset = b.displayOffset) :
    a = b := by
  have ha := all_getElem?_displayOffset a
  have hb := all_getElem?_displayOffset b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

theorem displayOrder_inj (a b : MechanicKeyword)
    (h : KeywordAbility.displayOrder (.simple (.mechanic a)) =
      KeywordAbility.displayOrder (.simple (.mechanic b))) :
    a = b := by
  have hOff : a.displayOffset = b.displayOffset := by
    have ha := displayOffset_lt_ward_gap a
    have hb := displayOffset_lt_ward_gap b
    simp only [KeywordAbility.displayOrder] at h
    split at h <;> split at h <;> omega
  exact displayOffset_inj a b hOff

end MechanicKeyword

/-! ### `CardDef` Equality & Printed-Characteristic Preservation -/

private theorem array_beq_refl {α : Type} [BEq α] (hrefl : ∀ x : α, (x == x) = true)
    (xs : Array α) : (xs == xs) = true := by
  show Array.isEqv xs xs (· == ·) = true
  rw [Array.isEqv_eq_decide]
  simp [hrefl]

private theorem option_beq_refl {α : Type} [BEq α] (hrefl : ∀ x : α, (x == x) = true)
    (o : Option α) : (o == o) = true := by
  cases o with
  | none => rfl
  | some x => exact hrefl x

private theorem manaCost_beq_refl (mc : ManaCost) : (mc == mc) = true := by
  cases mc with
  | mk syms =>
    show (syms == syms) = true
    exact array_beq_refl (fun s => beq_self_eq_true s) syms

private theorem colorSet_beq_refl (cs : ColorSet) : (cs == cs) = true := by
  cases cs with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private theorem supertype_beq_refl (s : Supertype) : (s == s) = true := by
  cases s <;> rfl

private theorem cardType_beq_refl (t : CardType) : (t == t) = true := by
  cases t <;> rfl

private theorem cardSubtype_beq_refl (s : CardSubtype) : (s == s) = true := by
  cases s with
  | mk id => show (id == id) = true; exact beq_self_eq_true id

private theorem printedStat_beq_refl (p : PrintedStat) : (p == p) = true := by
  cases p with
  | fixed n => show (n == n) = true; exact beq_self_eq_true n
  | star k => show (k == k) = true; exact beq_self_eq_true k
  | «variable» => rfl

private theorem deckLimit_beq_refl (d : DeckLimit) : (d == d) = true := by
  cases d with
  | unlimited => rfl
  | maxCopies n => exact beq_self_eq_true n

/-- Structural reflexivity of `beqCardDef` (and hence `(c == c) = true`) under
component `BEq` reflexivity for the nested ability/sub-face AST types. -/
theorem beqCardDef_refl (c : CardDef)
    (hkw : ∀ k : KeywordAbility, (k == k) = true)
    (hsa : ∀ s : SpellAbility, (s == s) = true)
    (haa : ∀ a : ActivatedAbility, (a == a) = true)
    (hta : ∀ t : TriggeredAbility, (t == t) = true)
    (hst : ∀ s : StaticAbility, (s == s) = true)
    (hsf : ∀ sf : SubFace, (sf == sf) = true) :
    beqCardDef c c = true := by
  unfold beqCardDef
  have h01 : (c.name == c.name) = true := beq_self_eq_true _
  have h02 : (c.manaCost == c.manaCost) = true := manaCost_beq_refl _
  have h03 : (c.colorIndicator == c.colorIndicator) = true := option_beq_refl colorSet_beq_refl _
  have h04 : (c.supertypes == c.supertypes) = true := array_beq_refl supertype_beq_refl _
  have h05 : (c.types == c.types) = true := array_beq_refl cardType_beq_refl _
  have h06 : (c.subtypes == c.subtypes) = true := array_beq_refl cardSubtype_beq_refl _
  have h07 : (c.isToken == c.isToken) = true := beq_self_eq_true _
  have h08 : (c.power == c.power) = true := option_beq_refl printedStat_beq_refl _
  have h09 : (c.toughness == c.toughness) = true := option_beq_refl printedStat_beq_refl _
  have h10 : (c.loyalty == c.loyalty) = true := beq_self_eq_true _
  have h11 : (c.defense == c.defense) = true := beq_self_eq_true _
  have h12 : (c.handModifier == c.handModifier) = true := beq_self_eq_true _
  have h13 : (c.lifeModifier == c.lifeModifier) = true := beq_self_eq_true _
  have h14 : (c.keywords == c.keywords) = true := array_beq_refl hkw _
  have h15 : (c.spellAbility == c.spellAbility) = true := option_beq_refl hsa _
  have h16 : (c.activatedAbilities == c.activatedAbilities) = true := array_beq_refl haa _
  have h17 : (c.triggeredAbilities == c.triggeredAbilities) = true := array_beq_refl hta _
  have h18 : (c.staticAbilities == c.staticAbilities) = true := array_beq_refl hst _
  have h19 : (c.subFaces == c.subFaces) = true := array_beq_refl hsf _
  have h20 : (c.deckLimitOverride == c.deckLimitOverride) = true := option_beq_refl deckLimit_beq_refl _
  have h21 : (c.lkiColors? == c.lkiColors?) = true := option_beq_refl colorSet_beq_refl _
  have h22 : (c.loyaltyIsX == c.loyaltyIsX) = true := beq_self_eq_true _
  have h23 : (c.isModalDfc == c.isModalDfc) = true := beq_self_eq_true _
  have h24 : (c.copyColors? == c.copyColors?) = true := option_beq_refl colorSet_beq_refl _
  simp only [h01, h02, h03, h04, h05, h06, h07, h08, h09, h10,
             h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, Bool.true_and]
  match hf : c.otherFace with
  | none => rfl
  | some back =>
    have hlt : sizeOf back < sizeOf c := by
      cases c; simp_all; omega
    exact beqCardDef_refl back hkw hsa haa hta hst hsf
termination_by sizeOf c

/-- `(c == c) = true` under component `ReflBEq` instances (including any `LawfulBEq`). -/
theorem CardDef.beq_refl (c : CardDef)
    [ReflBEq KeywordAbility] [ReflBEq SpellAbility] [ReflBEq ActivatedAbility]
    [ReflBEq TriggeredAbility] [ReflBEq StaticAbility] [ReflBEq SubFace] :
    (c == c) = true :=
  beqCardDef_refl c beq_self_eq_true beq_self_eq_true beq_self_eq_true
    beq_self_eq_true beq_self_eq_true beq_self_eq_true

namespace CardDef

/-- `CardDef.withKeyword` preserves every `CardDef` field other than `keywords`. -/
theorem withKeyword_preserves_printed (c : CardDef) (k : KeywordAbility) :
    (c.withKeyword k).name = c.name ∧
    (c.withKeyword k).manaCost = c.manaCost ∧
    (c.withKeyword k).colorIndicator = c.colorIndicator ∧
    (c.withKeyword k).supertypes = c.supertypes ∧
    (c.withKeyword k).types = c.types ∧
    (c.withKeyword k).subtypes = c.subtypes ∧
    (c.withKeyword k).isToken = c.isToken ∧
    (c.withKeyword k).power = c.power ∧
    (c.withKeyword k).toughness = c.toughness ∧
    (c.withKeyword k).loyalty = c.loyalty ∧
    (c.withKeyword k).defense = c.defense ∧
    (c.withKeyword k).handModifier = c.handModifier ∧
    (c.withKeyword k).lifeModifier = c.lifeModifier ∧
    (c.withKeyword k).spellAbility = c.spellAbility ∧
    (c.withKeyword k).activatedAbilities = c.activatedAbilities ∧
    (c.withKeyword k).triggeredAbilities = c.triggeredAbilities ∧
    (c.withKeyword k).staticAbilities = c.staticAbilities ∧
    (c.withKeyword k).otherFace = c.otherFace ∧
    (c.withKeyword k).subFaces = c.subFaces ∧
    (c.withKeyword k).deckLimitOverride = c.deckLimitOverride ∧
    (c.withKeyword k).lkiColors? = c.lkiColors? ∧
    (c.withKeyword k).copyColors? = c.copyColors? :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CardDef

end Mtg.Engine
