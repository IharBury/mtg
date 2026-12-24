import Mtg.Engine.Game.Activation
import Mtg.Engine.Proofs.RulesHasteCombat

/-!
# CR 702.10 Haste `{T}` & `{Q}` Activation & Mana-Ability Proofs (`Mtg.Engine.Proofs.RulesHaste`)

Re-exports `Mtg.Engine.Proofs.RulesHasteCombat` (AST, redundancy, keyword counters, CR 613.1f
Layer 6, summoning sickness, attacking legality, and haste-blocker restrictions) and proves
`clearSummoningSickFor` turn-start clearing plus CR 702.10c / 302.6 / 602.5a / 605.3 / 107.6
`{T}` and `{Q}` activated-ability and mana-ability legality (`Game/Activation.lean`,
`Game/ManaAbilities/PlainTap.lean`, `Game/ManaAbilities/Defs.lean`,
`Game/Layers/ApplyChange.lean`).
-/

namespace Mtg.Engine
namespace Game

private theorem except_bind_isOk_false_of_cont_haste {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hf : ∀ a, (f a).isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok a => exact hf a

private theorem except_ite_isOk_false_haste {ε β : Type}
    (c : Bool) (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if c = true then t else e).isOk = false := by
  cases c with
  | true => exact ht
  | false => exact he

private theorem except_throw_bind_isOk_false_haste {ε α β : Type}
    (msg : ε) (f : α → Except ε β) :
    ((throw msg : Except ε α) >>= f).isOk = false := rfl

private theorem except_bind_isOk_false_of_first_haste {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hx : x.isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok _ => exact Bool.noConfusion hx

private theorem zone_beq_battlefield_false_of_ne {z : Zone} (hne : z ≠ .battlefield) :
    (z == Zone.battlefield) = false := by
  cases z with
  | battlefield => exact absurd rfl hne
  | _ => rfl

/-- CR 302.6 / 805.4a / 810.2: `Game.clearSummoningSickFor` clears `summoningSick` on every
battlefield permanent controlled by `ap` or a teammate in `g.teamMembers ap` while preserving
array length. -/
theorem clearSummoningSickFor_clears_controlled (g : Game) (ap : PlayerId) (i : Nat)
    (hi : i < g.objects.size)
    (hbf : g.objects[i].zone = .battlefield)
    (hctrl : (g.teamMembers ap).any (fun tm => g.controlledBy g.objects[i] tm) = true) :
    ((g.clearSummoningSickFor ap).objects[i]'(by
      simpa [clearSummoningSickFor] using hi)).status.summoningSick = false := by
  unfold clearSummoningSickFor
  dsimp only
  rw [Array.getElem_map]
  have hz : (g.objects[i].zone == Zone.battlefield) = true := by rw [hbf]; rfl
  simp only [hz, Bool.true_and, hctrl, Bool.and_true]
  cases hs : g.objects[i].status.summoningSick with
  | true => rfl
  | false => simp [hs]

/-- CR 302.6: `Game.clearSummoningSickFor` leaves `summoningSick` unchanged on every object
that is either not on the battlefield or not controlled by `ap`'s team. -/
theorem clearSummoningSickFor_preserves_other (g : Game) (ap : PlayerId) (i : Nat)
    (hi : i < g.objects.size)
    (hother : g.objects[i].zone ≠ .battlefield ∨
      (g.teamMembers ap).any (fun tm => g.controlledBy g.objects[i] tm) = false) :
    ((g.clearSummoningSickFor ap).objects[i]'(by
      simpa [clearSummoningSickFor] using hi)) = g.objects[i] := by
  unfold clearSummoningSickFor
  dsimp only
  rw [Array.getElem_map]
  rcases hother with hnotbf | hnotctrl
  · have hbeq : (g.objects[i].zone == Zone.battlefield) = false :=
      zone_beq_battlefield_false_of_ne hnotbf
    simp [hbeq]
  · simp [hnotctrl]

/-! ### 8. CR 702.10c, CR 302.6, CR 602.5a, CR 605.3, CR 609.4 & CR 107.6 — `{T}` & `{Q}` Activated Abilities & Mana Abilities -/

/-- CR 609.4: On an empty battlefield, no permanent grants `activatesAsThoughHaste`. -/
theorem activatesAsThoughHaste_false_of_empty_battlefield (g : Game) (p : PlayerId)
    (hbf : g.battlefield = #[]) :
    g.activatesAsThoughHaste p = false := by
  unfold activatesAsThoughHaste
  simp [hbf]

/-- CR 702.10c / 302.6 / 605.3 / 609.4: When `o` has haste, the CR 302.6 summoning-sickness
conjunct in plain `{T}` mana-ability legality holds regardless of `o.status.summoningSick`. -/
theorem tapMana_haste_clause_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hh : g.hasHaste o = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  rfl

/-- CR 302.6 / 605.3: A noncreature permanent is unaffected by summoning sickness for plain
`{T}` mana abilities even without haste. -/
theorem tapMana_haste_clause_of_not_creature (g : Game) (p : PlayerId) (o : GameObject)
    (hcr : g.isCreature o = false) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  rfl

/-- CR 609.4 / 302.6 / 605.3: An active `activatesAsThoughHaste` override satisfies the
summoning-sickness conjunct for any creature `p` activates. -/
theorem tapMana_haste_clause_of_activatesAsThoughHaste (g : Game) (p : PlayerId) (o : GameObject)
    (has : g.activatesAsThoughHaste p = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true := by
  cases hcr : g.isCreature o with
  | false =>
    rw [hasSummoningSickness_false_of_not_creature g o hcr]
    rfl
  | true => simp [has]

/-- CR 702.10c / 302.6 / 605.3 / 609.4 (exact conjunct characterization on a summoning-sick
battlefield creature): The summoning-sickness guard for `{T}` mana abilities holds if and only
if `o` has haste or `p` has an active `activatesAsThoughHaste` effect. -/
theorem tapMana_haste_clause_iff_of_sick_creature (g : Game) (p : PlayerId) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    (!(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))) = true ↔
      g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  rw [hasSummoningSickness_eq_not_hasHaste_of_sick_creature g o hbf hcr hsick, hcr]
  cases g.hasHaste o <;> cases g.activatesAsThoughHaste p <;> decide

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
an active `activatesAsThoughHaste` override cannot be tapped for a plain `{T}` mana ability. -/
theorem canTapForPlainMana_false_of_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.canTapForPlainMana p o = false := by
  unfold canTapForPlainMana
  rw [hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno]
  simp [hnoAs]

/-- CR 702.10c / 302.6 / 605.3 / 609.4 (necessity): If a summoning-sick creature can be tapped
for a plain `{T}` mana ability (`Game.canTapForPlainMana p o = true`), then it has haste or
`p` has an active `activatesAsThoughHaste` effect. -/
theorem canTapForPlainMana_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject)
    (h : g.canTapForPlainMana p o = true)
    (hcr : g.isCreature o = true) (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  unfold canTapForPlainMana at h
  simp only [Bool.and_eq_true] at h
  have hbf : o.isOnBattlefield = true := h.1.1.1.1
  exact (tapMana_haste_clause_iff_of_sick_creature g p o hbf hcr hsick).mp h.2

/-- CR 702.10c / 302.6 / 605.3 (sufficiency): An untapped battlefield permanent controlled by
`p` with plain `{T}` mana abilities and haste can be tapped for plain mana even while
`o.status.summoningSick = true`. -/
theorem canTapForPlainMana_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hctrl : g.controlledBy o p = true)
    (huntap : o.status.tapped = false) (hmana : (g.manaAbilitiesOf o).isEmpty = false)
    (hh : g.hasHaste o = true) :
    g.canTapForPlainMana p o = true := by
  unfold canTapForPlainMana
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp [hbf, hctrl, huntap, hmana]

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
`activatesAsThoughHaste` is excluded from `Game.manaSources g p`. -/
theorem not_mem_manaSources_of_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (types : Array ManaType)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (o, types) ∉ g.manaSources p := by
  intro hmem
  unfold manaSources at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨x, _, hx⟩
  dsimp only at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · rename_i hnotSick
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨hxEq, _⟩
      subst hxEq
      have hs := hasSummoningSickness_of_sick_creature_without_haste g x hbf hcr hsick hno
      simp [hs, hnoAs] at hnotSick

/-- CR 702.10c / 302.6 / 605.3 (sufficiency): Any untapped permanent in `g.permanentsOf p` with
plain `{T}` mana abilities and haste is included in `Game.manaSources g p`, even when
`o.status.summoningSick = true`. -/
theorem mem_manaSources_of_hasHaste (g : Game) (p : PlayerId) (o : GameObject)
    (hperm : o ∈ g.permanentsOf p)
    (hmana : (g.manaAbilitiesOf o).isEmpty = false)
    (huntap : o.status.tapped = false)
    (hcanTap : g.cantBecomeTappedExceptAttacking o = false := by rfl)
    (hh : g.hasHaste o = true) :
    (o, g.manaAbilitiesOf o) ∈ g.manaSources p := by
  unfold manaSources
  rw [Array.mem_filterMap]
  refine ⟨o, hperm, ?_⟩
  simp [hmana, huntap, hcanTap, hasSummoningSickness_false_of_hasHaste g o hh]

/-- CR 702.10c / 302.6 / 605.3: A summoning-sick battlefield creature without haste and without
`activatesAsThoughHaste` for its controller yields no tap mana choices in
`Game.tapChoicesForSource`. -/
theorem tapChoicesForSource_empty_of_summoningSick_without_haste (g : Game)
    (o : GameObject) (types : Array ManaType) (cost : ManaCost)
    (dedupSingleTypes : Array ManaType → Array ManaType := id)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {})
    (maxZeroReps? : Option Nat := none) (needSingleTapResolution : Bool := true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste ((g.controllerOf o).getD o.owner) = false) :
    g.tapChoicesForSource o types cost dedupSingleTypes prop? spend maxZeroReps?
      needSingleTapResolution = #[] := by
  unfold tapChoicesForSource
  dsimp only
  rw [hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno]
  simp [hnoAs]

/-- CR 702.10c / 302.6 / 602.5a: When `o` has haste, the `{T}` summoning-sickness guard in
`Game.validateActivation` is `false` regardless of `o.status.summoningSick`. -/
theorem validateActivation_tap_guard_false_of_hasHaste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hh : g.hasHaste o = true) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp

/-- CR 302.6 / 602.5a: An activated ability whose cost does not include `{T}` (`ab.cost.tap = false`)
never triggers the summoning-sickness guard in `Game.validateActivation`, even on a
summoning-sick creature without haste. -/
theorem validateActivation_tap_guard_false_of_no_tap (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hnotap : ab.cost.tap = false) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  simp [hnotap]

/-- CR 302.6 / 602.5a: A noncreature permanent never triggers the `{T}` summoning-sickness guard
in `Game.validateActivation`, even without haste. -/
theorem validateActivation_tap_guard_false_of_not_creature (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hcr : g.isCreature o = false) :
    (ab.cost.tap && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  simp

/-- CR 702.10c / 302.6 / 602.5a / 107.6: When `o` has haste, the combined `{T}`/`{Q}`
summoning-sickness guard in `Game.validateActivation` is `false` regardless of
`o.status.summoningSick`. -/
theorem validateActivation_tapOrUntap_guard_false_of_hasHaste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hh : g.hasHaste o = true) :
    ((ab.cost.tap || ab.cost.untap) && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp

/-- CR 302.6 / 602.5a / 107.6: An activated ability whose cost includes neither `{T}` nor `{Q}`
never triggers the summoning-sickness guard in `Game.validateActivation`, even on a
summoning-sick creature without haste. -/
theorem validateActivation_tapOrUntap_guard_false_of_neither (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hnotap : ab.cost.tap = false) (hnountap : ab.cost.untap = false) :
    ((ab.cost.tap || ab.cost.untap) && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  simp [hnotap, hnountap]

/-- CR 302.6 / 602.5a / 107.6: A noncreature permanent never triggers the `{T}`/`{Q}`
summoning-sickness guard in `Game.validateActivation`, even without haste. -/
theorem validateActivation_tapOrUntap_guard_false_of_not_creature (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (hcr : g.isCreature o = false) :
    ((ab.cost.tap || ab.cost.untap) && g.hasSummoningSickness o &&
      !(g.isCreature o && g.activatesAsThoughHaste p)) = false := by
  rw [hasSummoningSickness_false_of_not_creature g o hcr]
  simp

/-- CR 702.10c / 302.6 / 602.5a / 605.3 / 107.6: A summoning-sick battlefield creature without
haste and without `activatesAsThoughHaste` fails `Game.manaAbilityTapUntapReady` for any mana
ability whose cost includes `{T}` or `{Q}`. -/
theorem manaAbilityTapUntapReady_false_of_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (htapOrUntap : (d.tap || d.untap) = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.manaAbilityTapUntapReady p o d = false := by
  unfold manaAbilityTapUntapReady
  rw [hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno]
  simp [htapOrUntap, hcr, hnoAs]

/-- CR 702.10c / 302.6 / 602.5a / 605.3 / 609.4 / 107.6 (necessity): If a summoning-sick
battlefield creature satisfies `Game.manaAbilityTapUntapReady` for a mana ability with `{T}`
or `{Q}`, then it has haste or `p` has an active `activatesAsThoughHaste` effect. -/
theorem manaAbilityTapUntapReady_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (h : g.manaAbilityTapUntapReady p o d = true)
    (htapOrUntap : (d.tap || d.untap) = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  cases hh : g.hasHaste o with
  | true => exact Or.inl rfl
  | false =>
    cases has : g.activatesAsThoughHaste p with
    | true => exact Or.inr rfl
    | false =>
      have hbad := manaAbilityTapUntapReady_false_of_summoningSick_without_haste
        g p o d htapOrUntap hbf hcr hsick hh has
      rw [h] at hbad
      exact Bool.noConfusion hbad

/-- CR 702.10c / 302.6 / 605.3 / 107.6 (sufficiency): A tapped battlefield permanent with haste
that can pay `{Q}` (`g.canUntapSelfForCost o = true`) satisfies `Game.manaAbilityTapUntapReady`
for a `{Q}`-only mana ability even while `o.status.summoningSick = true`. -/
theorem manaAbilityTapUntapReady_of_untap_hasHaste (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (hnotap : d.tap = false) (huntap : d.untap = true)
    (hcan : g.canUntapSelfForCost o = true)
    (hh : g.hasHaste o = true) :
    g.manaAbilityTapUntapReady p o d = true := by
  unfold manaAbilityTapUntapReady
  rw [hasSummoningSickness_false_of_hasHaste g o hh]
  simp [hnotap, huntap, hcan]

private theorem except_ite_prop_isOk_false_haste {ε β : Type}
    {P : Prop} [Decidable P] (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if P then t else e).isOk = false := by
  by_cases hP : P
  · simpa [hP] using ht
  · simpa [hP] using he

/-- Shared structural harness lifting `Game.validateActivationTapUntapCosts` failure
to `Game.validateActivation` failure (CR 107.5 / 107.6 / 118.3 / 122.1d / 302.6 / 602.5a). -/
theorem validateActivation_not_ok_of_tapUntap_not_ok (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfail : (g.validateActivationTapUntapCosts p o ab).isOk = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  have hstep : ∀ (k : Unit → Except String Unit),
      (g.validateActivationTapUntapCosts p o ab >>= k).isOk = false :=
    fun k => except_bind_isOk_false_of_first_haste _ k hfail
  delta validateActivation
  dsimp only
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_bind_isOk_false_of_cont_haste
  intro _
  apply except_bind_isOk_false_of_cont_haste
  intro _
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  apply except_ite_isOk_false_haste
  · apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
    apply except_ite_isOk_false_haste
    · cases ab.cost.netLoyaltyDelta 0 with
      | none => exact hstep _
      | some k =>
        dsimp only
        apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
        apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
        apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
        exact hstep _
    · exact hstep _
  · exact hstep _

/-- CR 702.10c / 302.6 / 602.5a / 107.6: `Game.validateActivationTapUntapCosts` rejects any
activated ability whose cost includes `{T}` or `{Q}` on a permanent affected by summoning
sickness (`g.hasSummoningSickness o = true`) unless `g.isCreature o && g.activatesAsThoughHaste p`. -/
theorem validateActivationTapUntapCosts_not_ok_of_hasSummoningSickness (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility)
    (htapOrUntap : (ab.cost.tap || ab.cost.untap) = true)
    (hs : g.hasSummoningSickness o = true)
    (hnoAs : (g.isCreature o && g.activatesAsThoughHaste p) = false) :
    (g.validateActivationTapUntapCosts p o ab).isOk = false := by
  unfold validateActivationTapUntapCosts
  simp only [htapOrUntap, hs, hnoAs, Bool.not_false, Bool.and_self, ↓reduceIte]
  repeat' (split; · rfl)
  rfl

/-- CR 702.10c / 302.6 / 602.5a / 107.6: `Game.validateActivation` rejects any activated
ability whose cost includes `{T}` or `{Q}` on a permanent affected by summoning sickness
(`g.hasSummoningSickness o = true`) unless `g.isCreature o && g.activatesAsThoughHaste p`. -/
theorem validateActivation_not_ok_of_tapOrUntap_hasSummoningSickness (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htapOrUntap : (ab.cost.tap || ab.cost.untap) = true)
    (hs : g.hasSummoningSickness o = true)
    (hnoAs : (g.isCreature o && g.activatesAsThoughHaste p) = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapUntap_not_ok g p o ab idx?
    (validateActivationTapUntapCosts_not_ok_of_hasSummoningSickness g p o ab htapOrUntap hs hnoAs)

/-- CR 702.10c / 302.6 / 602.5a: `Game.validateActivation` rejects any `{T}` activated ability
of a permanent affected by summoning sickness (`g.hasSummoningSickness o = true`) unless
`g.isCreature o && g.activatesAsThoughHaste p`. -/
theorem validateActivation_not_ok_of_tap_hasSummoningSickness (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htap : ab.cost.tap = true)
    (hs : g.hasSummoningSickness o = true)
    (hnoAs : (g.isCreature o && g.activatesAsThoughHaste p) = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapOrUntap_hasSummoningSickness g p o ab idx?
    (by simp [htap]) hs hnoAs

/-- CR 702.10c / 302.6 / 602.5a / 107.6: `Game.validateActivation` rejects any `{Q}` activated
ability of a permanent affected by summoning sickness (`g.hasSummoningSickness o = true`)
unless `g.isCreature o && g.activatesAsThoughHaste p`. -/
theorem validateActivation_not_ok_of_untap_hasSummoningSickness (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (huntap : ab.cost.untap = true)
    (hs : g.hasSummoningSickness o = true)
    (hnoAs : (g.isCreature o && g.activatesAsThoughHaste p) = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tapOrUntap_hasSummoningSickness g p o ab idx?
    (by simp [huntap]) hs hnoAs

/-- CR 702.10c / 302.6 / 602.5a: `Game.validateActivation` rejects any `{T}` activated ability
of a summoning-sick battlefield creature without haste and without an active
`activatesAsThoughHaste` override. -/
theorem validateActivation_not_ok_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_tap_hasSummoningSickness g p o ab idx? htap
    (hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno)
    (by simp [hcr, hnoAs])

/-- CR 702.10c / 302.6 / 602.5a / 107.6: `Game.validateActivation` rejects any `{Q}` activated
ability of a summoning-sick battlefield creature without haste and without an active
`activatesAsThoughHaste` override. -/
theorem validateActivation_not_ok_of_untap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (huntap : ab.cost.untap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_not_ok_of_untap_hasSummoningSickness g p o ab idx? huntap
    (hasSummoningSickness_of_sick_creature_without_haste g o hbf hcr hsick hno)
    (by simp [hcr, hnoAs])

/-- CR 702.10c / 302.6 / 602.5a / 609.4 (necessity): If `Game.validateActivation` succeeds
(`.ok ()`) for a `{T}` activated ability of a summoning-sick battlefield creature, then that
creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem validateActivation_ok_tap_summoningSick_requires_haste_or_asThough (g : Game)
    (p : PlayerId) (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hok : g.validateActivation p o ab idx? = .ok ())
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  cases hh : g.hasHaste o with
  | true => exact Or.inl rfl
  | false =>
    cases has : g.activatesAsThoughHaste p with
    | true => exact Or.inr rfl
    | false =>
      have hbad :=
        validateActivation_not_ok_of_tap_summoningSick_without_haste
          g p o ab idx? htap hbf hcr hsick hh has
      rw [hok] at hbad
      exact Bool.noConfusion hbad

/-- CR 702.10c / 302.6 / 602.5a / 609.4 / 107.6 (necessity): If `Game.validateActivation`
succeeds (`.ok ()`) for a `{Q}` activated ability of a summoning-sick battlefield creature,
then that creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem validateActivation_ok_untap_summoningSick_requires_haste_or_asThough (g : Game)
    (p : PlayerId) (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hok : g.validateActivation p o ab idx? = .ok ())
    (huntap : ab.cost.untap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  cases hh : g.hasHaste o with
  | true => exact Or.inl rfl
  | false =>
    cases has : g.activatesAsThoughHaste p with
    | true => exact Or.inr rfl
    | false =>
      have hbad :=
        validateActivation_not_ok_of_untap_summoningSick_without_haste
          g p o ab idx? huntap hbf hcr hsick hh has
      rw [hok] at hbad
      exact Bool.noConfusion hbad

/-- CR 702.10c / 302.6 / 602.5a / 107.6: For any non-turn-face-up `{Q}` activated ability of a
summoning-sick battlefield creature without haste and without `activatesAsThoughHaste`,
`Game.canActivate` returns `false`. -/
theorem canActivate_false_of_untap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (huntap : ab.cost.untap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_untap_summoningSick_without_haste
    g p o ab idx? huntap hbf hcr hsick hno hnoAs

/-- CR 702.10c / 302.6 / 602.5a / 609.4 / 107.6 (necessity): If `Game.canActivate` allows a
non-turn-face-up `{Q}` activated ability of a summoning-sick battlefield creature, then that
creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem canActivate_untap_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (h : g.canActivate p o ab idx? = true)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (huntap : ab.cost.untap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  unfold canActivate at h
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte] at h
  cases hval : g.validateActivation p o ab idx? with
  | error _ => simp [hval, Except.isOk, Except.toBool] at h
  | ok u =>
    cases u
    exact validateActivation_ok_untap_summoningSick_requires_haste_or_asThough
      g p o ab idx? hval huntap hbf hcr hsick

/-- CR 702.10c / 302.6 / 602.5a: For any non-turn-face-up `{T}` activated ability of a
summoning-sick battlefield creature without haste and without `activatesAsThoughHaste`,
`Game.canActivate` returns `false`. -/
theorem canActivate_false_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_tap_summoningSick_without_haste
    g p o ab idx? htap hbf hcr hsick hno hnoAs

/-- CR 702.10c / 302.6 / 602.5a / 609.4 (necessity): If `Game.canActivate` allows a
non-turn-face-up `{T}` activated ability of a summoning-sick battlefield creature, then that
creature must have haste or `p` must have an active `activatesAsThoughHaste` effect. -/
theorem canActivate_tap_summoningSick_requires_haste_or_asThough (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (h : g.canActivate p o ab idx? = true)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) :
    g.hasHaste o = true ∨ g.activatesAsThoughHaste p = true := by
  unfold canActivate at h
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte] at h
  cases hval : g.validateActivation p o ab idx? with
  | error _ => simp [hval, Except.isOk, Except.toBool] at h
  | ok u =>
    cases u
    exact validateActivation_ok_tap_summoningSick_requires_haste_or_asThough
      g p o ab idx? hval htap hbf hcr hsick

private theorem except_ite_false_isOk_haste {ε β : Type} {c : Bool} (hc : c = false)
    {t e : Except ε β} {b : Bool} (he : e.isOk = b) :
    (if c = true then t else e).isOk = b := by
  rw [hc]; exact he

/-- Shared helper lifting `Game.validateActivation` failure to `Game.activateAbility` failure
for any non-turn-face-up, non-mana activated ability. -/
theorem activateAbility_not_ok_of_validateActivation_not_ok_haste (g : Game)
    (p : PlayerId) (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (hval : (g.validateActivation p o ab (some abilityIdx)).isOk = false) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  have hne : (g.activatedAbilitiesOf o).isEmpty = false := by
    cases hemp : (g.activatedAbilitiesOf o).isEmpty with
    | false => rfl
    | true =>
      have hsz : (g.activatedAbilitiesOf o).size = 0 := by simpa [Array.isEmpty] using hemp
      have hnone : (g.activatedAbilitiesOf o)[abilityIdx]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hnone] at hab
      exact nomatch hab
  delta activateAbility
  rw [hfind]; dsimp only
  apply except_ite_false_isOk_haste hne
  rw [hab]; dsimp only
  apply except_ite_false_isOk_haste hnotTurnUp
  rw [hnotMana]; dsimp only
  apply except_ite_isOk_false_haste _ _ _ (except_throw_bind_isOk_false_haste _ _)
  exact except_bind_isOk_false_of_first_haste _ _ hval

/-- CR 702.10c / 302.6 / 602.5a / 107.6: `Game.activateAbility` rejects any non-turn-face-up,
non-mana `{Q}` activated ability of a summoning-sick battlefield creature without haste and
without an active `activatesAsThoughHaste` override. -/
theorem activateAbility_not_ok_of_untap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (huntap : ab.cost.untap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.activateAbility p id abilityIdx).isOk = false :=
  activateAbility_not_ok_of_validateActivation_not_ok_haste g p id abilityIdx o ab
    hfind hab hnotTurnUp hnotMana
    (validateActivation_not_ok_of_untap_summoningSick_without_haste
      g p o ab (some abilityIdx) huntap hbf hcr hsick hno hnoAs)

/-- CR 702.10c / 302.6 / 602.5a: `Game.activateAbility` rejects any non-turn-face-up, non-mana
`{T}` activated ability of a summoning-sick battlefield creature without haste and without an
active `activatesAsThoughHaste` override. -/
theorem activateAbility_not_ok_of_tap_summoningSick_without_haste (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotMana : (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (htap : ab.cost.tap = true)
    (hbf : o.isOnBattlefield = true) (hcr : g.isCreature o = true)
    (hsick : o.status.summoningSick = true) (hno : g.hasHaste o = false)
    (hnoAs : g.activatesAsThoughHaste p = false) :
    (g.activateAbility p id abilityIdx).isOk = false :=
  activateAbility_not_ok_of_validateActivation_not_ok_haste g p id abilityIdx o ab
    hfind hab hnotTurnUp hnotMana
    (validateActivation_not_ok_of_tap_summoningSick_without_haste
      g p o ab (some abilityIdx) htap hbf hcr hsick hno hnoAs)

end Game
end Mtg.Engine
