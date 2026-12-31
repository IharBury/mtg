import Mtg.Engine.Proofs.RulesHaste

/-!
# CR 107.6 Untap Symbol (`{Q}`) & CR 701.26b / 302.6 / 602.5a / 605.3 Proofs (`Mtg.Engine.Proofs.RulesUntapSymbol`)

Kernel-checked formal proofs for the untap symbol `{Q}` (**CR 107.6**), untap action legality
(**CR 701.26b**), summoning sickness and haste bypass (**CR 302.6 / 602.5a / 702.10c**),
CR 122.1d / 118.11 stun-counter replacement and *Fear of Sleep Paralysis* counter-removal locks,
CR 601.2h combined `{T}` + `{Q}` ordering, CR 605.3 `{Q}` mana-ability readiness and proposal
reservations, and `PermanentEvent.untapped` state-reducer combat preservation.
-/

namespace Mtg.Engine

/-! ### 1. AST & Cost Classification -/

/-- CR 107.6: `CostItem.untapSelf` classifies as `CostKind.untap`. -/
theorem CostItem.untapSelf_costKind? : CostItem.untapSelf.costKind? = some .untap := rfl

/-- CR 701.26b / 118.3: `CostItem.untapObjects` classifies as `CostKind.untap`. -/
theorem CostItem.untapObjects_costKind? (cnt : CostCountSpec) (pred : ObjectPred) :
    (CostItem.untapObjects cnt pred).costKind? = some .untap := rfl

/-- CR 107.3a: `CostItem.untapObjects` contains `{X}` iff its `CostCountSpec` does. -/
theorem CostItem.untapObjects_containsX (cnt : CostCountSpec) (pred : ObjectPred) :
    (CostItem.untapObjects cnt pred).containsX = cnt.containsX := by
  simp [CostItem.containsX]

/-- CR 701.26b / 118.3: `CostPick` classifies `.custom (.untapObjects ..)` as an untap pick,
not a tap pick and not a battlefield sacrifice/removal pick. -/
theorem CostPick.untapObjects_flags (cnt : CostCountSpec) (pred : ObjectPred) :
    let pk : CostPick := .custom (.untapObjects cnt pred)
    pk.isUntapPick = true ∧ pk.isTapPick = false ∧ pk.isBfSacRemoval = false := by
  simp [CostPick.isUntapPick, CostPick.isTapPick, CostPick.isBfSacRemoval]

/-- CR 107.6: `CostSpec.ofItem .untapSelf` has `untap = true` and `tap = false`. -/
theorem CostSpec.untap_ofItem_untapSelf :
    (CostSpec.ofItem .untapSelf).untap = true ∧ (CostSpec.ofItem .untapSelf).tap = false := by
  simp [CostSpec.ofItem, CostSpec.untap, CostSpec.tap]

/-- CR 107.6: `CostSpec.empty` and `CostSpec.tapOnly` do not include `{Q}`. -/
theorem CostSpec.untap_empty_and_tapOnly :
    CostSpec.empty.untap = false ∧ CostSpec.tapOnly.untap = false := by
  simp [CostSpec.empty, CostSpec.tapOnly, CostSpec.ofItem, CostSpec.untap]

/-- CR 107.6: `CostSpec.untap` holds iff `CostItem.untapSelf` appears in `c.items`. -/
theorem CostSpec.untap_iff_mem (c : CostSpec) :
    c.untap = true ↔ CostItem.untapSelf ∈ c.items := by
  unfold CostSpec.untap
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hmatch⟩
    have hEq : c.items[i]'hi = .untapSelf := by
      cases h : c.items[i]'hi <;> simp [h] at hmatch
      rfl
    rw [← hEq]
    exact Array.getElem_mem hi
  · intro hmem
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hEq⟩
    exact ⟨i, hi, by simp [hEq]⟩

/-- CR 107.6 / 107.3: `CostItem.untapSelf` does not contain `{X}` (`containsX = false`). -/
theorem CostItem.untapSelf_containsX : CostItem.untapSelf.containsX = false := by
  simp [CostItem.containsX]

/-- CR 107.6 / 113.6: Any activated ability whose cost includes `{Q}` requires its source
to be on the battlefield (`needsBattlefieldSource = true`). -/
theorem ActivatedAbility.needsBattlefieldSource_of_untap (ab : ActivatedAbility)
    (huntap : ab.cost.untap = true) :
    ab.needsBattlefieldSource = true := by
  unfold ActivatedAbility.needsBattlefieldSource
  simp [huntap]

/-- CR 106.12 / 107.6: Any mana ability whose cost includes `{Q}` is never classified as a
plain `{T}` mana ability (`Game.ManaAbilityDef.isPlainTapWithCost = false`). -/
theorem Game.ManaAbilityDef.isPlainTapWithCost_false_of_untap (d : Game.ManaAbilityDef)
    (effCost : ManaCost) (huntap : d.untap = true) :
    d.isPlainTapWithCost effCost = false := by
  have hmem : CostItem.untapSelf ∈ d.ability.cost.items :=
    (CostSpec.untap_iff_mem d.ability.cost).mp huntap
  cases h : d.isPlainTapWithCost effCost with
  | false => rfl
  | true =>
    unfold Game.ManaAbilityDef.isPlainTapWithCost at h
    simp only [Bool.and_eq_true, Array.all_eq_true] at h
    rw [Array.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hEq⟩
    have hbad := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i hi
    simp [hEq] at hbad

/-- CR 106.12 / 107.6: `Game.ManaAbilityDef.isPlainTap` is `false` whenever `d.untap = true`. -/
theorem Game.ManaAbilityDef.isPlainTap_false_of_untap (d : Game.ManaAbilityDef)
    (huntap : d.untap = true) :
    d.isPlainTap = false :=
  d.isPlainTapWithCost_false_of_untap d.cost huntap

namespace Game

/-! ### 2. `canUntapSelfForCost` & `canPayBothTapAndUntapSelf` Characterizations -/

/-- CR 107.6 / 701.26b / 101.2 / 122.1d: Exact characterization of `Game.canUntapSelfForCost`. -/
theorem canUntapSelfForCost_iff (g : Game) (o : GameObject) :
    g.canUntapSelfForCost o = true ↔
      o.isOnBattlefield = true ∧
      o.status.tapped = true ∧
      g.hostCantBecomeUntapped o = false ∧
      (o.status.stun > 0 → g.cantRemoveCounterFrom o .stun = false) := by
  unfold canUntapSelfForCost
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨hbf, htap⟩, hcant⟩, hstun⟩
    refine ⟨hbf, htap, hcant, fun hpos => ?_⟩
    rcases hstun with hzero | hrem
    · exact absurd hpos hzero
    · exact hrem
  · rintro ⟨hbf, htap, hcant, hstun⟩
    refine ⟨⟨⟨hbf, htap⟩, hcant⟩, ?_⟩
    by_cases hpos : o.status.stun > 0
    · exact Or.inr (hstun hpos)
    · exact Or.inl hpos

/-- CR 107.6 / 113.6: An object not on the battlefield (or phased out) cannot pay `{Q}`. -/
theorem canUntapSelfForCost_false_of_not_onBattlefield (g : Game) (o : GameObject)
    (hnotBf : o.isOnBattlefield = false) :
    g.canUntapSelfForCost o = false := by
  unfold canUntapSelfForCost
  simp [hnotBf]

/-- CR 107.6 / 701.26b: An already-untapped permanent cannot pay `{Q}`. -/
theorem canUntapSelfForCost_false_of_untapped (g : Game) (o : GameObject)
    (huntapped : o.status.tapped = false) :
    g.canUntapSelfForCost o = false := by
  unfold canUntapSelfForCost
  simp [huntapped]

/-- CR 101.2 / 614.17b: A permanent locked by "can't become untapped" cannot pay `{Q}`. -/
theorem canUntapSelfForCost_false_of_cantBecomeUntapped (g : Game) (o : GameObject)
    (hcant : g.hostCantBecomeUntapped o = true) :
    g.canUntapSelfForCost o = false := by
  unfold canUntapSelfForCost
  simp [hcant]

/-- CR 122.1d / ruling 9202 (*Fear of Sleep Paralysis*): A tapped permanent with a stun counter
whose stun counters cannot be removed cannot pay `{Q}`. -/
theorem canUntapSelfForCost_false_of_locked_stun (g : Game) (o : GameObject)
    (hstun : o.status.stun > 0) (hcantRem : g.cantRemoveCounterFrom o .stun = true) :
    g.canUntapSelfForCost o = false := by
  unfold canUntapSelfForCost
  simp [hstun, hcantRem]

/-- CR 118.11 / 122.1d: A tapped battlefield permanent with removable stun counter(s) and no
"can't become untapped" lock CAN pay `{Q}` (removing a stun counter instead of untapping). -/
theorem canUntapSelfForCost_of_removable_stun (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (htap : o.status.tapped = true)
    (hcant : g.hostCantBecomeUntapped o = false)
    (hrem : g.cantRemoveCounterFrom o .stun = false) :
    g.canUntapSelfForCost o = true := by
  rw [canUntapSelfForCost_iff]
  exact ⟨hbf, htap, hcant, fun _ => hrem⟩

/-- CR 107.5 / 107.6 / 122.1d / 601.2h: Exact characterization of `Game.canPayBothTapAndUntapSelf`. -/
theorem canPayBothTapAndUntapSelf_iff (g : Game) (o : GameObject) :
    g.canPayBothTapAndUntapSelf o = true ↔
      o.isOnBattlefield = true ∧
      g.hostCantBecomeUntapped o = false ∧
      (o.status.stun > 0 → g.cantRemoveCounterFrom o .stun = false) ∧
      (o.status.tapped = true → o.status.stun = 0) := by
  unfold canPayBothTapAndUntapSelf
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hbf, hcant⟩, hstun⟩, htapStun⟩
    refine ⟨hbf, hcant, fun hpos => ?_, fun ht => ?_⟩
    · rcases hstun with hzero | hrem
      · exact absurd hpos hzero
      · exact hrem
    · rcases htapStun with hnotTap | hzero
      · rw [ht] at hnotTap; exact Bool.noConfusion hnotTap
      · exact hzero
  · rintro ⟨hbf, hcant, hstun, htapStun⟩
    refine ⟨⟨⟨hbf, hcant⟩, ?_⟩, ?_⟩
    · by_cases hpos : o.status.stun > 0
      · exact Or.inr (hstun hpos)
      · exact Or.inl hpos
    · cases ht : o.status.tapped with
      | false => exact Or.inl rfl
      | true => exact Or.inr (htapStun ht)

/-- CR 122.1d / 601.2h: A tapped permanent with a stun counter cannot pay both `{Q}` and `{T}`
in a single activation cost because paying `{Q}` removes the stun counter instead of untapping it. -/
theorem canPayBothTapAndUntapSelf_false_of_tapped_with_stun (g : Game) (o : GameObject)
    (htap : o.status.tapped = true) (hstun : o.status.stun > 0) :
    g.canPayBothTapAndUntapSelf o = false := by
  cases h : g.canPayBothTapAndUntapSelf o with
  | false => rfl
  | true =>
    have ⟨_, _, _, hzero⟩ := (canPayBothTapAndUntapSelf_iff g o).mp h
    have h0 := hzero htap
    omega

/-- CR 601.2h / 122.1d: An untapped battlefield permanent with removable stun counter(s) CAN pay
both `{T}` and `{Q}` by paying `{T}` first and then `{Q}` (removing a stun counter). -/
theorem canPayBothTapAndUntapSelf_of_untapped_removable_stun (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (huntap : o.status.tapped = false)
    (hcant : g.hostCantBecomeUntapped o = false)
    (hrem : g.cantRemoveCounterFrom o .stun = false) :
    g.canPayBothTapAndUntapSelf o = true := by
  rw [canPayBothTapAndUntapSelf_iff]
  exact ⟨hbf, hcant, fun _ => hrem, fun ht => by rw [huntap] at ht; exact Bool.noConfusion ht⟩

/-! ### 3. `Game.validateActivation`, `Game.canActivate` & `Game.activateAbility` Contracts -/

/-- CR 118.3 / 107.6: `Game.validateActivationTapUntapCosts` rejects any activated ability with
more than one `{Q}` symbol in its cost (`untapSelfCount > 1`). -/
theorem validateActivationTapUntapCosts_not_ok_of_duplicate_untapSelf (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hdup : ab.cost.items.foldl (fun acc item => if (item == CostItem.untapSelf) = true then acc + 1 else acc) 0 > 1) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [hdup, ↓reduceIte]
  split <;> rfl

/-- CR 118.3 / 107.6: `Game.validateActivation` rejects any activated ability with more than
one `{Q}` symbol in its cost (`untapSelfCount > 1`). -/
theorem validateActivation_not_ok_of_duplicate_untapSelf (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hdup : ab.cost.items.foldl (fun acc item => if (item == CostItem.untapSelf) = true then acc + 1 else acc) 0 > 1) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_duplicate_untapSelf g p o ab hdup)

/-- CR 107.6 / 701.26b: `Game.validateActivationTapUntapCosts` rejects any `{Q}`-only activated
ability when the source permanent is already untapped (`o.status.tapped = false`). -/
theorem validateActivationTapUntapCosts_not_ok_of_untap_already_untapped (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hnotap : ab.cost.tap = false) (huntap : ab.cost.untap = true)
    (huntapped : o.status.tapped = false) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [hnotap, huntap, huntapped, Bool.not_false, Bool.and_self, Bool.false_and, ↓reduceIte]
  repeat' (split; · rfl)
  rfl

/-- CR 107.6 / 701.26b: `Game.validateActivation` rejects any `{Q}`-only activated ability
when the source permanent is already untapped (`o.status.tapped = false`). -/
theorem validateActivation_not_ok_of_untap_already_untapped (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotap : ab.cost.tap = false) (huntap : ab.cost.untap = true)
    (huntapped : o.status.tapped = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_untap_already_untapped g p o ab hnotap huntap huntapped)

/-- CR 101.2 / 614.17b / 107.6: `Game.validateActivationTapUntapCosts` rejects any `{Q}` activated
ability when `g.hostCantBecomeUntapped o = true`. -/
theorem validateActivationTapUntapCosts_not_ok_of_untap_cantBecomeUntapped (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (huntap : ab.cost.untap = true) (hcant : g.hostCantBecomeUntapped o = true) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [huntap, hcant, Bool.and_self, ↓reduceIte]
  repeat' (split; · rfl)
  rfl

/-- CR 101.2 / 614.17b / 107.6: `Game.validateActivation` rejects any `{Q}` activated ability
when `g.hostCantBecomeUntapped o = true`. -/
theorem validateActivation_not_ok_of_untap_cantBecomeUntapped (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (huntap : ab.cost.untap = true) (hcant : g.hostCantBecomeUntapped o = true) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_untap_cantBecomeUntapped g p o ab huntap hcant)

/-- CR 122.1d / ruling 9202 (*Fear of Sleep Paralysis*): `Game.validateActivationTapUntapCosts`
rejects any `{Q}` activated ability on a permanent carrying a stun counter when stun counters
cannot be removed from it. -/
theorem validateActivationTapUntapCosts_not_ok_of_untap_locked_stun (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (huntap : ab.cost.untap = true)
    (hstun : o.status.stun > 0) (hcantRem : g.cantRemoveCounterFrom o .stun = true) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [huntap, hstun, decide_true, hcantRem, Bool.and_self, ↓reduceIte]
  repeat' (split; · rfl)
  rfl

/-- CR 122.1d / ruling 9202 (*Fear of Sleep Paralysis*): `Game.validateActivation` rejects any
`{Q}` activated ability on a permanent carrying a stun counter when stun counters cannot be
removed from it. -/
theorem validateActivation_not_ok_of_untap_locked_stun (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (huntap : ab.cost.untap = true)
    (hstun : o.status.stun > 0) (hcantRem : g.cantRemoveCounterFrom o .stun = true) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_untap_locked_stun g p o ab huntap hstun hcantRem)

/-- CR 122.1d / 118.3 / 601.2h: `Game.validateActivationTapUntapCosts` rejects an activated
ability whose cost includes both `{T}` and `{Q}` when `o` is tapped and has a stun counter. -/
theorem validateActivationTapUntapCosts_not_ok_of_tap_and_untap_tapped_with_stun
    (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (htap : ab.cost.tap = true) (huntap : ab.cost.untap = true)
    (htapped : o.status.tapped = true) (hstun : o.status.stun > 0) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [htap, huntap, htapped, hstun, decide_true, Bool.and_self, ↓reduceIte]
  repeat' (split; · rfl)
  rfl

/-- CR 122.1d / 118.3 / 601.2h: `Game.validateActivation` rejects an activated ability whose cost
includes both `{T}` and `{Q}` when `o` is tapped and has a stun counter. -/
theorem validateActivation_not_ok_of_tap_and_untap_tapped_with_stun (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htap : ab.cost.tap = true) (huntap : ab.cost.untap = true)
    (htapped : o.status.tapped = true) (hstun : o.status.stun > 0) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_tap_and_untap_tapped_with_stun
      g p o ab htap huntap htapped hstun)

/-- CR 107.6 / 122.1d / 602.5a / 701.26b (sufficiency): `Game.validateActivationTapUntapCosts`
returns `.ok ()` for a non-duplicate `{Q}`-only ability when `o` is tapped, can become untapped,
has no unremovable stun counter, and is not blocked by summoning sickness. -/
theorem validateActivationTapUntapCosts_ok_of_untap_only (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hnotap : ab.cost.tap = false) (huntap : ab.cost.untap = true)
    (htapCnt : ab.cost.items.foldl (fun acc item => if (item == CostItem.tapSelf) = true then acc + 1 else acc) 0 ≤ 1)
    (huntapCnt : ab.cost.items.foldl (fun acc item => if (item == CostItem.untapSelf) = true then acc + 1 else acc) 0 ≤ 1)
    (htapped : o.status.tapped = true)
    (hcant : g.hostCantBecomeUntapped o = false)
    (hstun : o.status.stun > 0 → g.cantRemoveCounterFrom o .stun = false)
    (hnoSick : g.hasSummoningSickness o = false ∨ (g.isCreature o = true ∧ g.activatesAsThoughHaste p = true)) :
    g.validateActivationTapUntapCosts p o ab = .ok () := by
  unfold validateActivationTapUntapCosts
  have h1 : ¬ (ab.cost.items.foldl (fun acc item => if (item == CostItem.tapSelf) = true then acc + 1 else acc) 0 > 1) := by omega
  have h2 : ¬ (ab.cost.items.foldl (fun acc item => if (item == CostItem.untapSelf) = true then acc + 1 else acc) 0 > 1) := by omega
  have hstunGuard : (decide (o.status.stun > 0) && g.cantRemoveCounterFrom o .stun) = false := by
    by_cases hpos : o.status.stun > 0
    · simp [hpos, hstun hpos]
    · simp [hpos]
  rcases hnoSick with hns | ⟨hcr, has⟩
  · simp [h1, h2, hnotap, huntap, htapped, hcant, hstunGuard, hns]; rfl
  · simp [h1, h2, hnotap, huntap, htapped, hcant, hstunGuard, hcr, has]; rfl

/-- CR 107.6 / 113.6: `Game.validateActivationZone` rejects any non-battlefield activated ability
whose cost includes `{Q}` (hand, graveyard, exile, or command zone). -/
theorem validateActivationZone_not_ok_of_nonBattlefield_untap (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (huntap : ab.cost.untap = true)
    (hnonBf : (ab.isFromGraveyard || ab.isFromHand || ab.isFromExile || ab.activeZones.contains .command) = true) :
    (g.validateActivationZone p o ab isMana).isOk = false := by
  have hneeds : ab.needsBattlefieldSource = true := ab.needsBattlefieldSource_of_untap huntap
  delta validateActivationZone
  dsimp only
  cases hconf : ((ab.isFromGraveyard && ab.isFromHand) ||
      (ab.isFromGraveyard && ab.isFromExile) ||
      (ab.isFromHand && ab.isFromExile) ||
      (ab.activeZones.contains .command && (ab.isFromGraveyard || ab.isFromExile))) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hnonBf, hneeds, Bool.and_self]
    rfl

/-- CR 107.6 / 701.26b: `Game.canActivate` returns `false` for any non-turn-face-up `{Q}`-only
activated ability when `o` is already untapped. -/
theorem canActivate_false_of_untap_already_untapped (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotap : ab.cost.tap = false) (huntap : ab.cost.untap = true)
    (huntapped : o.status.tapped = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_untap_already_untapped g p o ab idx? hnotap huntap huntapped

/-- CR 101.2 / 107.6: `Game.canActivate` returns `false` for any non-turn-face-up `{Q}`
activated ability when `g.hostCantBecomeUntapped o = true`. -/
theorem canActivate_false_of_untap_cantBecomeUntapped (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (huntap : ab.cost.untap = true) (hcant : g.hostCantBecomeUntapped o = true) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_untap_cantBecomeUntapped g p o ab idx? huntap hcant

/-- CR 122.1d / ruling 9202: `Game.canActivate` returns `false` for any non-turn-face-up `{Q}`
activated ability when `o` has a stun counter that cannot be removed. -/
theorem canActivate_false_of_untap_locked_stun (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (huntap : ab.cost.untap = true)
    (hstun : o.status.stun > 0) (hcantRem : g.cantRemoveCounterFrom o .stun = true) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_untap_locked_stun g p o ab idx? huntap hstun hcantRem

/-- CR 107.6 / 701.26b: `Game.activateAbility` rejects any non-turn-face-up, non-mana `{Q}`-only
activated ability when `o` is already untapped. -/
theorem activateAbility_not_ok_of_untap_already_untapped (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (hnotap : ab.cost.tap = false) (huntap : ab.cost.untap = true)
    (huntapped : o.status.tapped = false) :
    (g.activateAbility p id abilityIdx).isOk = false :=
  activateAbility_not_ok_of_validateActivation_not_ok_haste g p id abilityIdx o ab
    hfind hab hnotTurnUp hnotMana
    (validateActivation_not_ok_of_untap_already_untapped g p o ab (some abilityIdx) hnotap huntap huntapped)

/-! ### 4. CR 605.3 `{Q}` Mana-Ability Readiness & CR 601.2g–h Proposal Reservations -/

/-- CR 107.6 / 701.26b / 605.3: An already-untapped permanent fails `Game.manaAbilityTapUntapReady`
for any `{Q}`-only mana ability. -/
theorem manaAbilityTapUntapReady_false_of_untap_already_untapped (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (hnotap : d.tap = false) (huntap : d.untap = true)
    (huntapped : o.status.tapped = false) :
    g.manaAbilityTapUntapReady p o d = false := by
  unfold manaAbilityTapUntapReady
  rw [canUntapSelfForCost_false_of_untapped g o huntapped]
  simp [hnotap, huntap]

/-- CR 101.2 / 107.6 / 605.3: A permanent locked by "can't become untapped" fails
`Game.manaAbilityTapUntapReady` for any `{Q}` mana ability. -/
theorem manaAbilityTapUntapReady_false_of_untap_cantBecomeUntapped (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (huntap : d.untap = true) (hcant : g.hostCantBecomeUntapped o = true) :
    g.manaAbilityTapUntapReady p o d = false := by
  unfold manaAbilityTapUntapReady
  cases htap : d.tap with
  | false =>
    rw [canUntapSelfForCost_false_of_cantBecomeUntapped g o hcant]
    simp [huntap]
  | true =>
    have hboth : g.canPayBothTapAndUntapSelf o = false := by
      unfold canPayBothTapAndUntapSelf; simp [hcant]
    simp [huntap, hboth]

/-- CR 122.1d / ruling 9202 / 605.3: A permanent with an unremovable stun counter fails
`Game.manaAbilityTapUntapReady` for any `{Q}` mana ability. -/
theorem manaAbilityTapUntapReady_false_of_untap_locked_stun (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (huntap : d.untap = true)
    (hstun : o.status.stun > 0) (hcantRem : g.cantRemoveCounterFrom o .stun = true) :
    g.manaAbilityTapUntapReady p o d = false := by
  unfold manaAbilityTapUntapReady
  cases htap : d.tap with
  | false =>
    rw [canUntapSelfForCost_false_of_locked_stun g o hstun hcantRem]
    simp [huntap]
  | true =>
    have hboth : g.canPayBothTapAndUntapSelf o = false := by
      unfold canPayBothTapAndUntapSelf; simp [hstun, hcantRem]
    simp [huntap, hboth]

/-- CR 302.6 / 605.3 / 107.6: A tapped noncreature permanent that can pay `{Q}` satisfies
`Game.manaAbilityTapUntapReady` for a `{Q}`-only mana ability even if `o.status.summoningSick = true`. -/
theorem manaAbilityTapUntapReady_of_untap_not_creature (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (hnotap : d.tap = false) (huntap : d.untap = true)
    (hcr : g.isCreature o = false) (hcan : g.canUntapSelfForCost o = true) :
    g.manaAbilityTapUntapReady p o d = true := by
  unfold manaAbilityTapUntapReady
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  simp [hnotap, huntap, hcan]

/-- CR 107.6 / 601.2h: `Game.sourceUntappedForCost` is `false` when `forObject = none`. -/
theorem sourceUntappedForCost_none (g : Game) (sid : ObjectId) (sinceIdx : Nat := 0) :
    g.sourceUntappedForCost sid none sinceIdx = false := rfl

/-- CR 107.6 / 601.2h: A recorded `PermanentEvent.untapped` event for `sid` with unreplaced
cause `.costPayment .untap p (some fid)` satisfies `Game.sourceUntappedForCost`. -/
theorem sourceUntappedForCost_of_untapped_event (g : Game) (sid fid : ObjectId)
    (sinceIdx turn : Nat) (snap : EventObject) (p : PlayerId) (cause : EventCause)
    (batch : Option BatchId)
    (hmem : GameEvent.rules turn (.permanent (.untapped snap)) cause batch ∈
      g.events.extract (min sinceIdx g.events.size) g.events.size)
    (hsid : snap.id = some sid)
    (hcause : cause.unreplaced = .costPayment .untap p (some fid)) :
    g.sourceUntappedForCost sid (some fid) sinceIdx = true := by
  unfold sourceUntappedForCost
  dsimp only
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hEq⟩
  exact ⟨i, hi, by simp [hEq, hsid, hcause]; cases sid; cases fid; simp [BEq.beq, instBEqObjectId.beq]⟩

/-- CR 107.6 / 118.11 / 122.1d / 601.2h: A recorded stun-counter removal event for `sid` (with
any `actor : Option PlayerId`, including `some ctrl`) whose unreplaced cause is
`.costPayment .untap p (some fid)` satisfies `Game.sourceUntappedForCost`. -/
theorem sourceUntappedForCost_of_stun_removed_event (g : Game) (sid fid : ObjectId)
    (sinceIdx turn n : Nat) (snap : EventObject) (actor : Option PlayerId)
    (p : PlayerId) (cause : EventCause) (batch : Option BatchId)
    (hmem : GameEvent.rules turn (.permanent (.counters (.object snap) .stun (.removed n) actor))
      cause batch ∈ g.events.extract (min sinceIdx g.events.size) g.events.size)
    (hsid : snap.id = some sid)
    (hcause : cause.unreplaced = .costPayment .untap p (some fid)) :
    g.sourceUntappedForCost sid (some fid) sinceIdx = true := by
  unfold sourceUntappedForCost
  dsimp only
  rw [Array.any_eq_true]
  rw [Array.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hEq⟩
  exact ⟨i, hi, by simp [hEq, hsid, hcause]; cases sid; cases fid; simp [BEq.beq, instBEqObjectId.beq]⟩

/-- CR 107.6 / 601.2g–h: When `prop` has an unpaid `untapSource` on `sid`,
`Game.proposedUntapReservedIds` reserves `#[sid]`. -/
theorem proposedUntapReservedIds_eq_singleton_of_unpaid (g : Game) (prop : ProposedSpell)
    (sid : ObjectId) (sinceIdx : Nat)
    (hsrc : prop.sourceId = some sid) (huntap : prop.untapSource = true)
    (hunpaid : prop.untapSourcePaid = false) :
    g.proposedUntapReservedIds prop sinceIdx = #[sid] := by
  unfold proposedUntapReservedIds
  simp [hsrc, huntap, hunpaid]

/-- CR 107.6 / 601.2g–h: Once `{Q}` has been paid for `prop`, `Game.proposedUntapReservedIds`
is empty. -/
theorem proposedUntapReservedIds_empty_of_paid (g : Game) (prop : ProposedSpell)
    (sid : ObjectId) (sinceIdx : Nat)
    (hsrc : prop.sourceId = some sid)
    (hpaid : prop.untapSourcePaid = true) :
    g.proposedUntapReservedIds prop sinceIdx = #[] := by
  unfold proposedUntapReservedIds
  simp [hsrc, hpaid]

/-- CR 107.6 / 601.2g–h: An activated-ability proposal with an unpaid `untapSource` requires
its source to remain on the battlefield (`proposedNeedsBattlefieldSource = true`). -/
theorem proposedNeedsBattlefieldSource_of_unpaid_untapSource (g : Game) (prop : ProposedSpell)
    (sid : ObjectId) (sinceIdx : Nat)
    (hsrc : prop.sourceId = some sid) (hkind : prop.kind = .activatedAbility)
    (huntap : prop.untapSource = true)
    (hunpaid : prop.untapSourcePaid = false) :
    g.proposedNeedsBattlefieldSource prop sinceIdx = true := by
  unfold proposedNeedsBattlefieldSource
  simp [hsrc, hkind, ProposalKind.isSpecialAction, huntap, hunpaid]
  decide

/-! ### 5. `PermanentEvent.untapped` Reducer — Untapping Preserves Combat State -/

/-- CR 701.26b / 107.6: Exact reduction of `applyPermanentTapPhaseEvent g (.untapped eo)`
when `findEventObjectIdx? g eo.id = some i`. -/
theorem applyPermanentTapPhaseEvent_untapped_eq
    (g : Game) (eo : EventObject) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    applyPermanentTapPhaseEvent g (.untapped eo) =
      let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
      let o := g.objects[i]'hi
      g.setObjectAt i { o with status := { o.status with tapped := false } } hi rfl rfl := by
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i j hj
    have hEq : j = i := Option.some.inj (hj.symm.trans hfind)
    subst hEq
    rfl
  · rename_i hnone
    rw [hfind] at hnone
    exact nomatch hnone

/-- CR 701.26b / 107.6: Applying `PermanentEvent.untapped` sets `status.tapped = false` while
preserving `status.attacking`, `status.attackingTarget`, `status.blocked`, and `status.blocking`
(untapping an attacking or blocking creature with `{Q}` does not remove it from combat). -/
theorem applyPermanentTapPhaseEvent_untapped_clears_tapped_preserves_combat
    (g : Game) (eo : EventObject) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    have hi : i < (applyPermanentTapPhaseEvent g (.untapped eo)).objects.size := by
      rw [applyPermanentTapPhaseEvent_untapped_eq g eo i hfind]
      simpa [setObjectAt] using g.option_bind_findObjectIdx?_lt eo.id i hfind
    let o0 := g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hfind)
    let o1 := (applyPermanentTapPhaseEvent g (.untapped eo)).objects[i]'hi
    o1.status.tapped = false ∧
      o1.status.attacking = o0.status.attacking ∧
      o1.status.attackingTarget = o0.status.attackingTarget ∧
      o1.status.blocked = o0.status.blocked ∧
      o1.status.blocking = o0.status.blocking := by
  have hres := applyPermanentTapPhaseEvent_untapped_eq g eo i hfind
  simp only [hres, setObjectAt, Array.getElem_set_self, Status.attacking, and_self]

/-- CR 107.6 / 701.26b / 122.1d / 601.2h: Exact characterization of `Game.canUntapSelfTwiceForCost`. -/
theorem canUntapSelfTwiceForCost_iff (g : Game) (o : GameObject) :
    g.canUntapSelfTwiceForCost o = true ↔
      g.canUntapSelfForCost o = true ∧ o.status.stun > 0 := by
  simp [canUntapSelfTwiceForCost]

/-- CR 107.6 / 701.26b / Crackleburr ruling (2008-08-01): With 0 stun counters, a permanent
cannot pay both `{Q}` and another untap cost. -/
theorem canUntapSelfTwiceForCost_false_of_zero_stun (g : Game) (o : GameObject)
    (hzero : o.status.stun = 0) :
    g.canUntapSelfTwiceForCost o = false := by
  simp [canUntapSelfTwiceForCost, hzero]

/-- CR 107.6 / 701.26b / Crackleburr ruling (2008-08-01): When an ability includes `{Q}`
(`untapSource = true`) and the source permanent `o` has 0 stun counters, `o` itself cannot
be chosen for an `Untap ...` (`CostItem.untapObjects`) cost item. -/
theorem costItemAllowsObject_untapObjects_self_false_of_untapSource_zero_stun
    (g : Game) (p : PlayerId) (cnt : CostCountSpec) (pred : ObjectPred) (o : GameObject)
    (tapSrc sacSrc discSrc exileGySrc : Bool)
    (hzero : o.status.stun = 0) :
    g.costItemAllowsObject p (some o.id) (.untapObjects cnt pred) o
      tapSrc sacSrc discSrc exileGySrc true = false := by
  unfold costItemAllowsObject
  cases hId : o.id
  simp [canUntapSelfTwiceForCost, hzero, bne, BEq.beq, instBEqObjectId.beq]

/-- CR 701.26b / 101.2 / 122.1d: A permanent that fails `canUntapSelfForCost` (already
untapped, locked by `hostCantBecomeUntapped`, or carrying a locked stun counter) cannot
pay an `Untap ...` (`CostItem.untapObjects`) cost item. -/
theorem costItemAllowsObject_untapObjects_false_of_cantUntapSelfForCost
    (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (cnt : CostCountSpec) (pred : ObjectPred) (o : GameObject)
    (tapSrc sacSrc discSrc exileGySrc untapSrc : Bool)
    (hcant : g.canUntapSelfForCost o = false) :
    g.costItemAllowsObject p sourceId (.untapObjects cnt pred) o
      tapSrc sacSrc discSrc exileGySrc untapSrc = false := by
  unfold costItemAllowsObject
  simp [hcant]

end Game
end Mtg.Engine
