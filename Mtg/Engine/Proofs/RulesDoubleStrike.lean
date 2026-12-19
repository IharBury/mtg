import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesDoubleStrikeLayer6

/-!
# CR 702.4 Double Strike Combat & Turn-Machine Proofs (`Mtg.Engine.Proofs.RulesDoubleStrike`)

Re-exports `Mtg.Engine.Proofs.RulesDoubleStrikeLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves combat-step
detection, assignment selection, event-journal recording, and second combat damage step
scheduling (`Game/Turns.lean`, `Game/Combat.lean`, `Game/CombatAssignment.lean`).
-/

namespace Mtg.Engine
namespace Game

/-! ### 5. Combat Detection & Assignment Selection (Current-Keyword & Assignment-Journal Predicates)

Note on timing scope relative to CR 510.4 and CR 702.4b–d:
CR 510.4 and CR 702.4b fix both assigning sets when the first combat damage step begins (only
creatures with first strike or double strike as that step begins assign in the first step;
remaining attackers and blockers that had neither as that step began, plus remaining attackers and
blockers that currently have double strike, assign in the second step). `Mtg.Engine` does not
snapshot a separate begin-of-step set; instead, `combatHasFirstStrike` and the first-step branch of
`creaturesAssigningCombatDamage` check current `hasFirstStrike` / `hasDoubleStrike` while
`firstStrikeDamageDone = false`, and the second-step branch combines current `hasDoubleStrike` with
assignment-journal membership in `firstStrikeAssignedThisCombat`. Among the theorems below,
`mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike` directly establishes the CR 702.4b
/ 510.4 "currently have double strike" arm; the remaining theorems establish the exact
current-keyword and assignment-journal predicates implemented by the engine and do not establish
begin-of-step snapshotting or dealt-damage history. -/

/-- `Game.combatHasFirstStrike` holds if and only if at least one attacking or blocking creature on
the battlefield currently satisfies `g.hasFirstStrike` or `g.hasDoubleStrike` (current-keyword
query; does not establish the CR 510.4 / 702.4b begin-of-step timing test). -/
theorem combatHasFirstStrike_iff (g : Game) :
    g.combatHasFirstStrike = true ↔
      ∃ o ∈ g.battlefield,
        g.isCreature o = true ∧
          (g.hasFirstStrike o = true ∨ g.hasDoubleStrike o = true) ∧
          (o.status.attacking = true ∨ o.status.blocking.isEmpty = false) := by
  unfold combatHasFirstStrike
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨o, hmem, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
    exact ⟨o, Array.mem_toList_iff.mp hmem, hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨o, hmem, hcr, hfsds, hcomb⟩
    refine ⟨o, Array.mem_toList_iff.mpr hmem, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨⟨hcr, hfsds⟩, hcomb⟩

/-- An attacking creature on the battlefield that currently has `g.hasDoubleStrike o = true` makes
`Game.combatHasFirstStrike = true`. -/
theorem combatHasFirstStrike_of_attacking_doubleStrike (g : Game) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hatk : o.status.attacking = true) (hds : g.hasDoubleStrike o = true) :
    g.combatHasFirstStrike = true :=
  (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, Or.inl hatk⟩

/-- A blocking creature on the battlefield that currently has `g.hasDoubleStrike o = true` makes
`Game.combatHasFirstStrike = true`. -/
theorem combatHasFirstStrike_of_blocking_doubleStrike (g : Game) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hblk : o.status.blocking.isEmpty = false) (hds : g.hasDoubleStrike o = true) :
    g.combatHasFirstStrike = true :=
  (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, Or.inr hblk⟩

/-- When no attacking or blocking creature on the battlefield currently satisfies `hasFirstStrike`
or `hasDoubleStrike`, `Game.combatHasFirstStrike = false` (non-combat creatures with double strike
do not make it `true`). -/
theorem combatHasFirstStrike_false_of_none_in_combat (g : Game)
    (hnone : ∀ o ∈ g.battlefield,
      g.isCreature o = true →
      (o.status.attacking = true ∨ o.status.blocking.isEmpty = false) →
      g.hasFirstStrike o = false ∧ g.hasDoubleStrike o = false) :
    g.combatHasFirstStrike = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  rcases (combatHasFirstStrike_iff g).mp htrue with ⟨o, hbf, hcr, hfsds, hcomb⟩
  rcases hnone o hbf hcr hcomb with ⟨hnoFs, hnoDs⟩
  rcases hfsds with hfs | hds
  · exact Bool.noConfusion (hnoFs.symm.trans hfs)
  · exact Bool.noConfusion (hnoDs.symm.trans hds)

/-- When `g.combatHasFirstStrike = false` and `g.firstStrikeAssignedThisCombat.isEmpty = true`,
`Game.creaturesAssigningCombatDamage` returns every attacking (or blocking) creature on the
battlefield. -/
theorem creaturesAssigningCombatDamage_normal_eq (g : Game) (forAttackers : Bool)
    (hnoFs : g.combatHasFirstStrike = false)
    (hnoPrev : g.firstStrikeAssignedThisCombat.isEmpty = true) :
    g.creaturesAssigningCombatDamage forAttackers =
      if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty) := by
  unfold creaturesAssigningCombatDamage
  simp [hnoFs, hnoPrev]

/-- While `g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`,
`Game.creaturesAssigningCombatDamage` filters attacking (or blocking) creatures by current
`g.hasFirstStrike o || g.hasDoubleStrike o` (a current-keyword query rather than a CR 510.4 /
702.4b begin-of-step snapshot). -/
theorem creaturesAssigningCombatDamage_firstStep_eq (g : Game) (forAttackers : Bool)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false) :
    g.creaturesAssigningCombatDamage forAttackers =
      (if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty)).filter
        (fun o => g.hasFirstStrike o || g.hasDoubleStrike o) := by
  unfold creaturesAssigningCombatDamage
  simp [hfs, hnotDone]

/-- Membership characterization of `Game.creaturesAssigningCombatDamage` while
`g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`: an object is included if and
only if it is an attacking (or blocking) creature on the battlefield currently satisfying
`g.hasFirstStrike` or `g.hasDoubleStrike` (current-keyword predicate, not a begin-of-step
snapshot). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_iff (g : Game) (forAttackers : Bool)
    (o : GameObject)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔
      o ∈ g.battlefield ∧ g.isCreature o = true ∧
        (if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false) ∧
        (g.hasFirstStrike o = true ∨ g.hasDoubleStrike o = true) := by
  rw [creaturesAssigningCombatDamage_firstStep_eq g forAttackers hfs hnotDone]
  cases forAttackers with
  | true =>
    simp only [↓reduceIte, Array.mem_filter, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun ⟨⟨hbf, hcr, hatk⟩, hkw⟩ => ⟨hbf, hcr, hatk, hkw⟩,
      fun ⟨hbf, hcr, hatk, hkw⟩ => ⟨⟨hbf, hcr, hatk⟩, hkw⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    exact ⟨fun ⟨⟨hbf, hcr, hblk⟩, hkw⟩ => ⟨hbf, hcr, hblk, hkw⟩,
      fun ⟨hbf, hcr, hblk, hkw⟩ => ⟨⟨hbf, hcr, hblk⟩, hkw⟩⟩

/-- While `g.firstStrikeDamageDone = false`, an attacking creature on the battlefield that currently
has double strike (`g.hasDoubleStrike o = true`) belongs to `g.creaturesAssigningCombatDamage true`
(current-keyword predicate). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_of_attacking_doubleStrike (g : Game)
    (o : GameObject) (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hatk : o.status.attacking = true) (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage true := by
  have hfs := combatHasFirstStrike_of_attacking_doubleStrike g o hbf hcr hatk hds
  exact (mem_creaturesAssigningCombatDamage_firstStep_iff g true o hfs hnotDone).mpr
    ⟨hbf, hcr, hatk, Or.inr hds⟩

/-- While `g.firstStrikeDamageDone = false`, a blocking creature on the battlefield that currently
has double strike (`g.hasDoubleStrike o = true`) belongs to
`g.creaturesAssigningCombatDamage false` (current-keyword predicate). -/
theorem mem_creaturesAssigningCombatDamage_firstStep_of_blocking_doubleStrike (g : Game)
    (o : GameObject) (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hblk : o.status.blocking.isEmpty = false) (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    o ∈ g.creaturesAssigningCombatDamage false := by
  have hfs := combatHasFirstStrike_of_blocking_doubleStrike g o hbf hcr hblk hds
  exact (mem_creaturesAssigningCombatDamage_firstStep_iff g false o hfs hnotDone).mpr
    ⟨hbf, hcr, hblk, Or.inr hds⟩

/-- While `g.combatHasFirstStrike = true` and `g.firstStrikeDamageDone = false`, a creature with
current `g.hasFirstStrike o = false` and `g.hasDoubleStrike o = false` is excluded from
`g.creaturesAssigningCombatDamage forAttackers`. -/
theorem not_mem_creaturesAssigningCombatDamage_firstStep_of_neither (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hfs : g.combatHasFirstStrike = true) (hnotDone : g.firstStrikeDamageDone = false)
    (hnoFs : g.hasFirstStrike o = false) (hnoDs : g.hasDoubleStrike o = false) :
    o ∉ g.creaturesAssigningCombatDamage forAttackers := by
  intro hmem
  rcases (mem_creaturesAssigningCombatDamage_firstStep_iff g forAttackers o hfs hnotDone).mp hmem
    with ⟨_, _, _, hkw⟩
  rcases hkw with h1 | h2
  · exact Bool.noConfusion (hnoFs.symm.trans h1)
  · exact Bool.noConfusion (hnoDs.symm.trans h2)

/-- When `g.firstStrikeDamageDone = true`, `Game.creaturesAssigningCombatDamage` always filters the
remaining attackers (or blockers) by assignment-journal membership in
`g.firstStrikeAssignedThisCombat` combined with current `g.hasDoubleStrike`—even when
`g.combatHasFirstStrike = false`. This characterizes the engine's assignment-journal plus
current-keyword filter rather than a CR 510.4 / 702.4b begin-of-step snapshot. -/
theorem creaturesAssigningCombatDamage_secondStep_eq (g : Game) (forAttackers : Bool)
    (hdone : g.firstStrikeDamageDone = true) :
    g.creaturesAssigningCombatDamage forAttackers =
      (if forAttackers then
        g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
      else
        g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty)).filter
        (fun o =>
          if g.firstStrikeAssignedThisCombat.any (· == o.id) then
            g.hasDoubleStrike o
          else
            true) := by
  unfold creaturesAssigningCombatDamage
  dsimp only
  by_cases hcond : (!g.combatHasFirstStrike && g.firstStrikeAssignedThisCombat.isEmpty) = true
  · simp only [hcond, ↓reduceIte]
    have hemp : g.firstStrikeAssignedThisCombat.isEmpty = true := (Bool.and_eq_true _ _).mp hcond |>.2
    have hsz : g.firstStrikeAssignedThisCombat.size = 0 := by simpa [Array.isEmpty] using hemp
    have hnil : g.firstStrikeAssignedThisCombat = #[] := Array.eq_empty_of_size_eq_zero hsz
    rw [hnil]
    have hfilt : ∀ xs : Array GameObject,
        xs.filter (fun o =>
          if (#[] : Array ObjectId).any (· == o.id) then g.hasDoubleStrike o else true) = xs := by
      intro xs
      apply Array.ext'
      rw [Array.toList_filter]
      induction xs.toList with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons]
        have hany : (#[] : Array ObjectId).any (· == x.id) = false := by simp
        simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (List.cons x) ih
    exact (hfilt _).symm
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hdone, Bool.not_true]

private theorem objectId_beq_iff (a b : ObjectId) : (a == b) = true ↔ a = b := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      change (x == y) = true ↔ ObjectId.mk x = ObjectId.mk y
      rw [beq_iff_eq]
      exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem array_any_objectId_eq_iff (ids : Array ObjectId) (id : ObjectId) :
    ids.any (· == id) = true ↔ id ∈ ids := by
  rw [← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hmem, hbeq⟩
    rw [(objectId_beq_iff x id).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨id, hmem, (objectId_beq_iff id id).mpr rfl⟩

/-- Exact membership characterization of `Game.creaturesAssigningCombatDamage` when
`g.firstStrikeDamageDone = true`: an object is included if and only if it is a remaining attacking
(or blocking) creature on the battlefield and, whenever `o.id ∈ g.firstStrikeAssignedThisCombat`,
it currently satisfies `g.hasDoubleStrike o = true`. This proves the engine's assignment-journal
plus current-keyword predicate rather than the CR 510.4 / 702.4b begin-of-step timing test. -/
theorem mem_creaturesAssigningCombatDamage_secondStep_iff (g : Game) (forAttackers : Bool)
    (o : GameObject) (hdone : g.firstStrikeDamageDone = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔
      o ∈ g.battlefield ∧ g.isCreature o = true ∧
        (if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false) ∧
        (o.id ∈ g.firstStrikeAssignedThisCombat → g.hasDoubleStrike o = true) := by
  rw [creaturesAssigningCombatDamage_secondStep_eq g forAttackers hdone]
  have hpred : (if g.firstStrikeAssignedThisCombat.any (· == o.id) then g.hasDoubleStrike o
      else true) = true ↔ (o.id ∈ g.firstStrikeAssignedThisCombat → g.hasDoubleStrike o = true) := by
    by_cases hmem : o.id ∈ g.firstStrikeAssignedThisCombat
    · have hany : g.firstStrikeAssignedThisCombat.any (· == o.id) = true :=
        (array_any_objectId_eq_iff _ _).mpr hmem
      simp [hany, hmem]
    · have hany : g.firstStrikeAssignedThisCombat.any (· == o.id) = false :=
        Bool.eq_false_iff.mpr (fun h => hmem ((array_any_objectId_eq_iff _ _).mp h))
      simp [hany, hmem]
  cases forAttackers with
  | true =>
    simp only [↓reduceIte, Array.mem_filter, Bool.and_eq_true, hpred]
    exact ⟨fun ⟨⟨hbf, hcr, hatk⟩, hp⟩ => ⟨hbf, hcr, hatk, hp⟩,
      fun ⟨hbf, hcr, hatk, hp⟩ => ⟨⟨hbf, hcr, hatk⟩, hp⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', hpred]
    exact ⟨fun ⟨⟨hbf, hcr, hblk⟩, hp⟩ => ⟨hbf, hcr, hblk, hp⟩,
      fun ⟨hbf, hcr, hblk, hp⟩ => ⟨⟨hbf, hcr, hblk⟩, hp⟩⟩

/-- When `g.firstStrikeDamageDone = true`, for any remaining attacking (or blocking) creature on the
battlefield whose id is recorded in `g.firstStrikeAssignedThisCombat`, membership in
`g.creaturesAssigningCombatDamage forAttackers` holds if and only if current
`g.hasDoubleStrike o = true`. This establishes the engine's assignment-journal plus current-keyword
biconditional (not CR 510.4 / 702.4b–d begin-of-step snapshotting or dealt-damage history). -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_assigned_iff (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers ↔ g.hasDoubleStrike o = true := by
  rw [mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone]
  exact ⟨fun ⟨_, _, _, hdsImp⟩ => hdsImp hprev, fun hds => ⟨hbf, hcr, hrole, fun _ => hds⟩⟩

/-- CR 702.4b / 510.4 ("currently have double strike" arm): When `g.firstStrikeDamageDone = true`,
any remaining attacking (or blocking) creature on the battlefield that currently has double strike
(`g.hasDoubleStrike o = true`) is included in `g.creaturesAssigningCombatDamage forAttackers`,
regardless of whether `o.id ∈ g.firstStrikeAssignedThisCombat`. -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mpr
    ⟨hbf, hcr, hrole, fun _ => hds⟩

/-- When `g.firstStrikeDamageDone = true`, a remaining attacking (or blocking) creature on the
battlefield that has first strike (`g.hasSimpleKeyword o .firstStrike = true`), is recorded in
`g.firstStrikeAssignedThisCombat`, and currently has double strike (`g.hasDoubleStrike o = true`)
is included in `g.creaturesAssigningCombatDamage forAttackers`. (Engine-level assignment-journal +
current-keyword counterpart related to CR 702.4d; does not establish begin-of-step timing or that
combat damage was dealt in the first step.) -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_assigned_firstStrike_and_doubleStrike
    (g : Game) (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (_hfs : g.hasSimpleKeyword o .firstStrike = true)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat)
    (hds : g.hasDoubleStrike o = true) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_of_assigned_iff g forAttackers o hdone hbf hcr
    hrole hprev).mpr hds

/-- When `g.firstStrikeDamageDone = true`, a creature whose id is recorded in
`g.firstStrikeAssignedThisCombat` and whose current `g.hasDoubleStrike o = false` is excluded from
`g.creaturesAssigningCombatDamage forAttackers`. (Engine-level assignment-journal + current-keyword
counterpart related to CR 702.4c; only excludes ids recorded in `CombatEvent.damageAssigned true`
and does not establish CR 510.4 / 702.4c begin-of-step timing if double strike was lost before the
assignment batch was stored.) -/
theorem not_mem_creaturesAssigningCombatDamage_secondStep_of_assigned_without_doubleStrike
    (g : Game) (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hprev : o.id ∈ g.firstStrikeAssignedThisCombat)
    (hnoDs : g.hasDoubleStrike o = false) :
    o ∉ g.creaturesAssigningCombatDamage forAttackers := by
  intro hmem
  rcases (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mp hmem
    with ⟨_, _, _, hdsImp⟩
  exact Bool.noConfusion (hnoDs.symm.trans (hdsImp hprev))

/-- When `g.firstStrikeDamageDone = true`, any remaining attacking (or blocking) creature on the
battlefield whose id is not recorded in `g.firstStrikeAssignedThisCombat` is included in
`g.creaturesAssigningCombatDamage forAttackers` regardless of `g.hasDoubleStrike o`. (Proves the
engine's assignment-journal exclusion test, not the CR 510.4 / 702.4b begin-of-step "had neither
first strike nor double strike as that step began" test.) -/
theorem mem_creaturesAssigningCombatDamage_secondStep_of_not_assigned (g : Game)
    (forAttackers : Bool) (o : GameObject)
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hnotPrev : o.id ∉ g.firstStrikeAssignedThisCombat) :
    o ∈ g.creaturesAssigningCombatDamage forAttackers :=
  (mem_creaturesAssigningCombatDamage_secondStep_iff g forAttackers o hdone).mpr
    ⟨hbf, hcr, hrole, fun hmem => absurd hmem hnotPrev⟩

/-! ### 6. Event-Journal State, Assignment Recording & Second Combat Damage Step Scheduling -/

private theorem range_forIn'_zero_done {β : Type} (n : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:n] → β → Id (ForInStep β))
    (hpos : 0 < n) (r : β)
    (h0 : ∀ hmem : 0 ∈ [:n], f 0 hmem init = pure (.done r)) :
    forIn' [:n] init f = pure r := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  cases n with
  | zero => omega
  | succ m =>
    have hsz : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
    simp only [hsz, List.range'_succ, List.forIn'_cons]
    rw [h0 _]
    rfl

private theorem list_forIn'_range'_shift {β : Type} (s m : Nat) (init : β)
    (f : (i : Nat) → i ∈ List.range' (s + 1) m 1 → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ List.range' s m 1 → β → Id (ForInStep β))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ List.range' (s + 1) m 1) (h2 : j ∈ List.range' s m 1)
      (b : β), f (j + 1) h1 b = f' j h2 b) :
    forIn' (List.range' (s + 1) m 1) init f = forIn' (List.range' s m 1) init f' := by
  induction m generalizing s init with
  | zero => rfl
  | succ m' ih =>
    simp only [List.range'_succ, List.forIn'_cons]
    have hs1 : s + 1 ∈ List.range' (s + 1) (m' + 1) 1 := by simp [List.range'_succ]
    have hs0 : s ∈ List.range' s (m' + 1) 1 := by simp [List.range'_succ]
    rw [hshift s hs1 hs0 init]
    cases f' s hs0 init with
    | done b => rfl
    | yield b =>
      exact ih (s + 1) b _ _ fun j h1 h2 b' =>
        hshift j (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) b'

private theorem range_forIn'_succ_yield {β : Type} (m : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:(m + 1)] → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ [:m] → β → Id (ForInStep β))
    (h0 : ∀ hmem : 0 ∈ [:(m + 1)], f 0 hmem init = pure (.yield init))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ [:(m + 1)]) (h2 : j ∈ [:m]) (b : β),
      f (j + 1) h1 b = f' j h2 b) :
    forIn' [:(m + 1)] init f = forIn' [:m] init f' := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hsz1 : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
  have hsz0 : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
  simp only [hsz1, hsz0, List.range'_succ, List.forIn'_cons]
  rw [h0 _]
  exact list_forIn'_range'_shift 0 m init _ _ fun j _ _ b => hshift j _ _ b

/-- Event-journal base case: with an empty event journal, `Game.firstStrikeDamageDone = false`. -/
theorem firstStrikeDamageDone_empty_events (g : Game) (hemp : g.events = #[]) :
    g.firstStrikeDamageDone = false := by
  unfold firstStrikeDamageDone
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- Event-journal base case: with an empty event journal, `Game.pendingRegularCombatDamage = false`. -/
theorem pendingRegularCombatDamage_empty_events (g : Game) (hemp : g.events = #[]) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- Event-journal query: while `g.firstStrikeDamageDone = false`,
`g.firstStrikeAssignedThisCombat` is empty. -/
theorem firstStrikeAssignedThisCombat_empty_of_not_done (g : Game)
    (hnotDone : g.firstStrikeDamageDone = false) :
    g.firstStrikeAssignedThisCombat = #[] := by
  unfold firstStrikeAssignedThisCombat
  simp [hnotDone]

/-- Event-journal transition: once `TurnEvent.extraStepAdded .combatDamage .afterCurrent` is
appended as the latest event in `g.events`, `Game.firstStrikeDamageDone` becomes `true`. -/
theorem firstStrikeDamageDone_of_last_extraStep (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent))) :
    g.firstStrikeDamageDone = true := by
  unfold firstStrikeDamageDone
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal transition: once `TurnEvent.extraStepAdded .combatDamage .afterCurrent` is
appended as the latest event in `g.events`, `Game.pendingRegularCombatDamage` becomes `true`. -/
theorem pendingRegularCombatDamage_of_last_extraStep (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent))) :
    g.pendingRegularCombatDamage = true := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal transition: once `TurnEvent.stepBegan .combatDamage p` is appended as the latest
event in `g.events`, `Game.pendingRegularCombatDamage` clears to `false`. -/
theorem pendingRegularCombatDamage_false_of_last_stepBegan_combatDamage (g : Game)
    (prev : Array GameEvent) (ev : GameEvent) (p : PlayerId)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.stepBegan .combatDamage p))) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal preservation: appending `TurnEvent.stepBegan st p` (in particular for
`st = .combatDamage`) preserves `Game.firstStrikeDamageDone`. -/
theorem firstStrikeDamageDone_eq_of_push_stepBegan (g g' : Game) (ev : GameEvent) (st : Step)
    (p : PlayerId) (hevs : g'.events = g.events.push ev)
    (hch : ev.change = .rules (.turn (.stepBegan st p))) :
    g'.firstStrikeDamageDone = g.firstStrikeDamageDone := by
  unfold firstStrikeDamageDone
  have hsz : g'.events.size = g.events.size + 1 := by rw [hevs, Array.size_push]
  have hrew : ∀ (n : Nat) (hn : n = g.events.size + 1)
      (f : (i : Nat) → i ∈ [:n] → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
      (f' : (i : Nat) → i ∈ [:g.events.size] → Option Bool × Unit →
        Id (ForInStep (Option Bool × Unit))),
      (∀ hmem : 0 ∈ [:n], f 0 hmem (none, ()) = pure (.yield (none, ()))) →
      (∀ (j : Nat) (h1 : j + 1 ∈ [:n]) (h2 : j ∈ [:g.events.size]) (b : Option Bool × Unit),
        f (j + 1) h1 b = f' j h2 b) →
      forIn' [:n] (none, ()) f = forIn' [:g.events.size] (none, ()) f' := by
    intro n hn f f' h0 hsh
    subst hn
    exact range_forIn'_succ_yield g.events.size (none, ()) f f' h0 hsh
  rw [hrew g'.events.size hsz]
  · intro _
    dsimp only
    have h0 : g'.events[g'.events.size - 1 - 0]'(by omega) = ev := by simp [hevs]
    rw [h0, hch]
  · intro j h1 h2 _
    dsimp only
    have hj : j < g.events.size := h2.upper
    have hget : g'.events[g'.events.size - 1 - (j + 1)]'(by omega) =
        g.events[g.events.size - 1 - j]'(by omega) := by
      have hidx : g'.events.size - 1 - (j + 1) = g.events.size - 1 - j := by omega
      have hlt : g.events.size - 1 - j < g.events.size := by omega
      calc g'.events[g'.events.size - 1 - (j + 1)]'(by omega)
          = g'.events[g.events.size - 1 - j]'(by omega) := by simp only [hidx]
        _ = (g.events.push ev)[g.events.size - 1 - j]'(by rw [Array.size_push]; omega) := by
            simp only [hevs]
        _ = g.events[g.events.size - 1 - j]'hlt := Array.getElem_push_lt hlt
    rw [hget]

/-- Event-journal reset: appending `TurnEvent.phaseEnded ph` as the latest event in `g.events`
resets `Game.firstStrikeDamageDone` to `false`. -/
theorem firstStrikeDamageDone_false_of_last_phaseEnded (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (ph : Phase) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.phaseEnded ph))) :
    g.firstStrikeDamageDone = false := by
  unfold firstStrikeDamageDone
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- Event-journal reset: appending `TurnEvent.phaseEnded ph` as the latest event in `g.events`
resets `Game.pendingRegularCombatDamage` to `false`. -/
theorem pendingRegularCombatDamage_false_of_last_phaseEnded (g : Game) (prev : Array GameEvent)
    (ev : GameEvent) (ph : Phase) (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.turn (.phaseEnded ph))) :
    g.pendingRegularCombatDamage = false := by
  unfold pendingRegularCombatDamage
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- CR 510.1: Any legal combat-damage assignment batch accepted by `checkCombatAssignmentBatch`
must include an assignment entry for every creature in
`g.creaturesAssigningCombatDamage forAttackers`. -/
theorem checkCombatAssignmentBatch_ok_includes_assigning (g : Game) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hmem : o ∈ g.creaturesAssigningCombatDamage forAttackers) :
    ∃ a ∈ batch, a.source = o.id := by
  unfold checkCombatAssignmentBatch at hok
  dsimp only [bind, Except.bind] at hok
  split at hok
  · cases hok
  · by_cases hbad :
        (batch.size != ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).size ||
          !((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
            (fun id => batch.any (·.source == id))) = true
    · simp only [hbad, ↓reduceIte] at hok
      cases hok
    · have hall : ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
          (fun id => batch.any (·.source == id)) = true := by
        cases h : ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).all
            (fun id => batch.any (·.source == id)) with
        | true => rfl
        | false =>
          exfalso
          apply hbad
          simp only [h, Bool.not_false, Bool.or_true]
      rw [← Array.all_toList, List.all_eq_true] at hall
      have hidMem : o.id ∈ ((g.creaturesAssigningCombatDamage forAttackers).map (·.id)).toList := by
        rw [Array.toList_map, List.mem_map]
        exact ⟨o, Array.mem_toList_iff.mpr hmem, rfl⟩
      have hany := hall o.id hidMem
      rw [← Array.any_toList, List.any_eq_true] at hany
      rcases hany with ⟨a, haMem, hsrc⟩
      exact ⟨a, Array.mem_toList_iff.mp haMem, (objectId_beq_iff a.source o.id).mp hsrc⟩

/-- CR 510.1 (current-keyword first-step batch): While `g.firstStrikeDamageDone = false`, any legal
combat-damage assignment batch accepted by `checkCombatAssignmentBatch` must include an assignment
entry for every attacking creature (when `forAttackers = true`) or blocking creature (when
`forAttackers = false`) on the battlefield that currently has `g.hasDoubleStrike o = true`. -/
theorem checkCombatAssignmentBatch_ok_firstStep_includes_doubleStrike (g : Game)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ a ∈ batch, a.source = o.id := by
  have hmem : o ∈ g.creaturesAssigningCombatDamage forAttackers := by
    cases forAttackers with
    | true =>
      exact mem_creaturesAssigningCombatDamage_firstStep_of_attacking_doubleStrike g o hbf hcr
        hrole hds hnotDone
    | false =>
      exact mem_creaturesAssigningCombatDamage_firstStep_of_blocking_doubleStrike g o hbf hcr
        hrole hds hnotDone
  exact checkCombatAssignmentBatch_ok_includes_assigning g forAttackers batch o hok hmem

/-- CR 702.4b / 510.1 / 510.4 ("currently have double strike" arm): When
`g.firstStrikeDamageDone = true`, any legal combat-damage assignment batch accepted by
`checkCombatAssignmentBatch` must include an assignment entry for every remaining attacking (or
blocking) creature on the battlefield that currently has `g.hasDoubleStrike o = true`. -/
theorem checkCombatAssignmentBatch_ok_secondStep_includes_doubleStrike (g : Game)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) (o : GameObject)
    (hok : checkCombatAssignmentBatch g forAttackers batch = .ok ())
    (hdone : g.firstStrikeDamageDone = true)
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hrole : if forAttackers then o.status.attacking = true else o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true) :
    ∃ a ∈ batch, a.source = o.id :=
  checkCombatAssignmentBatch_ok_includes_assigning g forAttackers batch o hok
    (mem_creaturesAssigningCombatDamage_secondStep_of_doubleStrike g forAttackers o hdone hbf hcr
      hrole hds)

/-- Whenever `Game.storeCombatAssignments` succeeds, it records `GameEvent.combatDamageAssigned`
tagged with `firstStrike := g.combatHasFirstStrike && !g.firstStrikeDamageDone`. -/
theorem storeCombatAssignments_ok_spec (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g') :
    ∃ batch : Array CreatureCombatAssignment,
      g.completeCombatAssignments forAttackers listed = .ok batch ∧
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := g.combatHasFirstStrike && !g.firstStrikeDamageDone)) := by
  unfold storeCombatAssignments at hok
  dsimp only [bind, Except.bind] at hok
  cases hc : g.completeCombatAssignments forAttackers listed with
  | error e => rw [hc] at hok; cases hok
  | ok batch =>
    rw [hc] at hok
    dsimp only at hok
    cases hchk : checkCombatAssignmentBatch g forAttackers batch with
    | error e => rw [hchk] at hok; cases hok
    | ok u =>
      cases u
      rw [hchk] at hok
      dsimp only at hok
      injection hok with hg'
      exact ⟨batch, rfl, hchk, hg'.symm⟩

/-- While `g.firstStrikeDamageDone = false`, if an attacking or blocking creature on the battlefield
currently has `g.hasDoubleStrike o = true`, `Game.storeCombatAssignments` records the assignment
batch with `firstStrike := true`. -/
theorem storeCombatAssignments_ok_firstStep_of_doubleStrike (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game) (o : GameObject)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g')
    (hbf : o ∈ g.battlefield) (hcr : g.isCreature o = true)
    (hcomb : o.status.attacking = true ∨ o.status.blocking.isEmpty = false)
    (hds : g.hasDoubleStrike o = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ batch : Array CreatureCombatAssignment,
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := true)) := by
  have hfs : g.combatHasFirstStrike = true :=
    (combatHasFirstStrike_iff g).mpr ⟨o, hbf, hcr, Or.inr hds, hcomb⟩
  rcases storeCombatAssignments_ok_spec g forAttackers listed g' hok with ⟨batch, _, hchk, hg'⟩
  refine ⟨batch, hchk, ?_⟩
  simpa [hfs, hnotDone] using hg'

/-- When `g.firstStrikeDamageDone = true`, `Game.storeCombatAssignments` records the assignment
batch with `firstStrike := false`. -/
theorem storeCombatAssignments_ok_secondStep (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) (g' : Game)
    (hok : g.storeCombatAssignments forAttackers listed = .ok g')
    (hdone : g.firstStrikeDamageDone = true) :
    ∃ batch : Array CreatureCombatAssignment,
      checkCombatAssignmentBatch g forAttackers batch = .ok () ∧
      g' = g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch
        (firstStrike := false)) := by
  rcases storeCombatAssignments_ok_spec g forAttackers listed g' hok with ⟨batch, _, hchk, hg'⟩
  refine ⟨batch, hchk, ?_⟩
  simpa [hdone] using hg'

private theorem forIn_batch_preserves_mem (xs : List CreatureCombatAssignment)
    (out : Array ObjectId) (target : ObjectId) (hmem : target ∈ out) :
    target ∈ (forIn (m := Id) xs out fun a acc =>
      if !acc.contains a.source then pure (ForInStep.yield (acc.push a.source))
      else pure (ForInStep.yield acc)).run := by
  induction xs generalizing out with
  | nil => exact hmem
  | cons a rest ih =>
    simp only [List.forIn_cons]
    split
    · exact ih _ (Array.mem_push.mpr (Or.inl hmem))
    · exact ih _ hmem

private theorem forIn_batch_mem_of_mem (xs : List CreatureCombatAssignment)
    (out : Array ObjectId) (a : CreatureCombatAssignment) (ha : a ∈ xs) :
    a.source ∈ (forIn (m := Id) xs out fun a' acc =>
      if !acc.contains a'.source then pure (ForInStep.yield (acc.push a'.source))
      else pure (ForInStep.yield acc)).run := by
  induction xs generalizing out with
  | nil => cases ha
  | cons hd rest ih =>
    simp only [List.forIn_cons]
    rcases List.mem_cons.mp ha with rfl | hrest
    · by_cases hc : out.contains a.source = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmem : a.source ∈ out := by
          rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true] at hc
          rcases hc with ⟨y, hyMem, hyBeq⟩
          rw [(objectId_beq_iff a.source y).mp hyBeq]
          exact Array.mem_toList_iff.mp hyMem
        exact forIn_batch_preserves_mem rest out a.source hmem
      · have hcF : out.contains a.source = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.not_false, ↓reduceIte]
        exact forIn_batch_preserves_mem rest (out.push a.source) a.source Array.mem_push_self
    · split
      · exact ih _ hrest
      · exact ih _ hrest

private theorem list_forIn'_monotone_mem_core {α : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Option (Array ObjectId) × Array ObjectId →
      Id (ForInStep (Option (Array ObjectId) × Array ObjectId)))
    (hmono : ∀ (x : α) (hx : x ∈ xs) (acc : Array ObjectId) (target : ObjectId),
      target ∈ acc →
      match (f x hx (none, acc)).run with
      | .done (some r, _) => target ∈ r
      | .done (none, acc') => target ∈ acc'
      | .yield (none, acc') => target ∈ acc'
      | .yield (some _, _) => False)
    (init : Array ObjectId) (target : ObjectId) (hinit : target ∈ init) :
    match (forIn' (m := Id) xs (none, init) f).run with
    | (some r, _) => target ∈ r
    | (none, acc) => target ∈ acc := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons hd rest ih =>
    simp only [List.forIn'_cons]
    rw [Id.run_bind]
    have hhd := hmono hd List.mem_cons_self init target hinit
    cases hstep : (f hd List.mem_cons_self (none, init)).run with
    | done p =>
      rcases p with ⟨p1, p2⟩
      rw [hstep] at hhd
      cases p1 with
      | some r => exact hhd
      | none => exact hhd
    | yield p =>
      rcases p with ⟨p1, p2⟩
      rw [hstep] at hhd
      cases p1 with
      | some r => exact False.elim hhd
      | none =>
        exact ih (fun x hx => f x (List.mem_cons_of_mem _ hx))
          (fun x hx acc t ht => hmono x (List.mem_cons_of_mem _ hx) acc t ht) p2 hhd

private theorem list_forIn'_monotone_mem {α : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Option (Array ObjectId) × Array ObjectId →
      Id (ForInStep (Option (Array ObjectId) × Array ObjectId)))
    (k : Option (Array ObjectId) × Array ObjectId → Id (Array ObjectId))
    (hmono : ∀ (x : α) (hx : x ∈ xs) (acc : Array ObjectId) (target : ObjectId),
      target ∈ acc →
      match (f x hx (none, acc)).run with
      | .done (some r, _) => target ∈ r
      | .done (none, acc') => target ∈ acc'
      | .yield (none, acc') => target ∈ acc'
      | .yield (some _, _) => False)
    (init : Array ObjectId) (target : ObjectId) (hinit : target ∈ init)
    (hk : ∀ p : Option (Array ObjectId) × Array ObjectId,
      (match p with | (some r, _) => target ∈ r | (none, acc) => target ∈ acc) →
      target ∈ (k p).run) :
    target ∈ (forIn' (m := Id) xs (none, init) f >>= k).run := by
  rw [Id.run_bind]
  exact hk _ (list_forIn'_monotone_mem_core xs f hmono init target hinit)

/-- Event-journal propagation: when a first-strike combat-damage assignment event
(`CombatEvent.damageAssigned true forAtk batch`) is immediately followed by
`TurnEvent.extraStepAdded .combatDamage .afterCurrent` at the end of `g.events`, every creature
whose assignment appears in `batch` is recorded in `g.firstStrikeAssignedThisCombat`. -/
theorem firstStrikeAssignedThisCombat_mem_of_damageAssigned_then_extraStep (g : Game)
    (prev : Array GameEvent) (evAssign evExtra : GameEvent) (forAtk : Bool)
    (batch : Array CreatureCombatAssignment) (a : CreatureCombatAssignment)
    (hevs : g.events = (prev.push evAssign).push evExtra)
    (hassign : evAssign.change = .rules (.combat (.damageAssigned true forAtk batch)))
    (hextra : evExtra.change = .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)))
    (ha : a ∈ batch) :
    a.source ∈ g.firstStrikeAssignedThisCombat := by
  have hdone : g.firstStrikeDamageDone = true :=
    firstStrikeDamageDone_of_last_extraStep g (prev.push evAssign) evExtra hevs hextra
  unfold firstStrikeAssignedThisCombat
  simp only [hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsz : g.events.size = prev.size + 2 := by rw [hevs, Array.size_push, Array.size_push]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hrsize : ([:g.events.size] : Std.Legacy.Range).size = prev.size + 2 := by
    simp [Std.Legacy.Range.size, hsz]
  simp only [hrsize, List.range'_succ, List.forIn'_cons]
  have h0 : g.events[g.events.size - 1 - 0]'(by omega) = evExtra := by
    have hidx : g.events.size - 1 - 0 = (prev.push evAssign).size := by simp [hsz]
    calc g.events[g.events.size - 1 - 0]'(by omega)
        = g.events[(prev.push evAssign).size]'(by rw [hevs]; simp) := by simp only [hidx]
      _ = ((prev.push evAssign).push evExtra)[(prev.push evAssign).size]'(by simp) := by
          simp only [hevs]
      _ = evExtra := Array.getElem_push_eq
  have h1 : g.events[g.events.size - 1 - 1]'(by omega) = evAssign := by
    have hidx : g.events.size - 1 - 1 = prev.size := by omega
    have hlt : prev.size < (prev.push evAssign).size := by simp
    calc g.events[g.events.size - 1 - 1]'(by omega)
        = g.events[prev.size]'(by omega) := by simp only [hidx]
      _ = ((prev.push evAssign).push evExtra)[prev.size]'(by rw [Array.size_push, Array.size_push]; omega) := by
          simp only [hevs]
      _ = (prev.push evAssign)[prev.size]'hlt := Array.getElem_push_lt hlt
      _ = evAssign := Array.getElem_push_eq
  simp only [h0, hextra, h1, hassign, bind_assoc, pure_bind]
  rw [Id.run_bind]
  have hbatchMem :
      a.source ∈ (forIn (m := Id) batch #[] fun a' acc =>
        if !acc.contains a'.source then pure (ForInStep.yield (acc.push a'.source))
        else pure (ForInStep.yield acc)).run := by
    rw [← Array.forIn_toList]
    exact forIn_batch_mem_of_mem batch.toList #[] a (Array.mem_toList_iff.mpr ha)
  refine list_forIn'_monotone_mem _ _ _ ?_ _ a.source hbatchMem ?_
  · intro x hx acc target ht
    dsimp only [bind, pure, Id.run]
    split
    · next heq =>
      split at heq <;> cases heq
      all_goals exact ht
    · next heq =>
      split at heq <;> cases heq
    · next heq =>
      split at heq <;> cases heq
      · rw [← Array.forIn_toList]
        exact forIn_batch_preserves_mem _ acc target ht
      · exact ht
    · next heq =>
      split at heq <;> cases heq
  · intro ⟨p1, p2⟩ hp
    cases p1 with
    | some r => exact hp
    | none => exact hp

/-- In `Game.dealAssignedCombatDamageWith`, once `g.firstStrikeDamageDone = true`, the
first-strike step flag `fs` evaluates to `false`. -/
theorem dealAssignedCombatDamageWith_secondStep_flag_false (g : Game)
    (hdone : g.firstStrikeDamageDone = true) :
    ((g.combatHasFirstStrike || g.hasFirstStrikeAssignmentInCurrentStep) &&
      !g.firstStrikeDamageDone) = false := by
  simp [hdone]

/-- Two-step scheduling (supporting CR 702.4b / 510.4): an outer call to
`Game.dealAssignedCombatDamageWith` with `g.currentBatch = none`, `g.firstStrikeDamageDone = false`,
and `g.combatHasFirstStrike = true ∨ g.hasFirstStrikeAssignmentInCurrentStep = true` schedules the
second combat damage step—either chaining `.addExtraCombatDamageStep` when paused for a replacement
choice or SBA, or directly recording `GameEvent.extraStepAdded ... .combatDamage .afterCurrent`
before draining. -/
theorem dealAssignedCombatDamageWith_firstStep_schedules_extraStep (g : Game)
    (drain : TrampolineDrain) (startIdx : Nat)
    (houter : g.currentBatch = none)
    (hfs : g.combatHasFirstStrike = true ∨ g.hasFirstStrikeAssignmentInCurrentStep = true)
    (hnotDone : g.firstStrikeDamageDone = false) :
    ∃ gBody : Game,
      g.dealAssignedCombatDamageWith drain startIdx false =
        if gBody.sbaPaused ||
            (match gBody.pending with | .chooseReplacement .. => true | _ => false) then
          let gChained := gBody.chainWork .addExtraCombatDamageStep
          gChained.ensureControlOwner gChained.activePlayer
        else
          let gExtra := gBody.record (GameEvent.extraStepAdded gBody.turnNumber .combatDamage
            .afterCurrent (cause := .gameRule .stepAdvance))
          gExtra.ensureControlOwnerAndDrainIfIdleWith drain gExtra.activePlayer := by
  unfold dealAssignedCombatDamageWith
  have hfsTrue :
      ((g.combatHasFirstStrike || g.hasFirstStrikeAssignmentInCurrentStep) &&
        !g.firstStrikeDamageDone) = true := by
    rcases hfs with h1 | h2
    · simp [h1, hnotDone]
    · simp [h2, hnotDone]
  simp only [hfsTrue, houter, Option.isNone_none, Option.isSome_none, Bool.not_false, Bool.and_self,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Two-step bound (supporting CR 702.4b / 510.4): an outer call to
`Game.dealAssignedCombatDamageWith` once `g.firstStrikeDamageDone = true` (`g.currentBatch = none`)
never schedules an additional combat damage step—neither chaining `.addExtraCombatDamageStep` nor
recording `GameEvent.extraStepAdded ... .combatDamage .afterCurrent`. -/
theorem dealAssignedCombatDamageWith_secondStep_no_extraStep (g : Game)
    (drain : TrampolineDrain) (startIdx : Nat)
    (houter : g.currentBatch = none)
    (hdone : g.firstStrikeDamageDone = true) :
    ∃ gBody : Game,
      g.dealAssignedCombatDamageWith drain startIdx false =
        if gBody.sbaPaused ||
            (match gBody.pending with | .chooseReplacement .. => true | _ => false) then
          gBody.ensureControlOwner gBody.activePlayer
        else
          gBody.ensureControlOwnerAndDrainIfIdleWith drain gBody.activePlayer := by
  unfold dealAssignedCombatDamageWith
  simp only [hdone, Bool.not_true, Bool.and_false, houter, Option.isNone_none, Option.isSome_none,
    Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Turn-machine scheduling (supporting CR 702.4b / 510.4): when advancing out of `.combatDamage`
with `g1.pendingRegularCombatDamage = true` (`g1 := g.emptyManaPools`, `g.over = false`),
`Game.stepTurnMachineWith g drain .advanceStep` chains `.beginStepCont .combatDamage` instead of
proceeding to `.endOfCombat`. -/
theorem stepTurnMachineWith_advanceStep_combatDamage_secondStep (g : Game)
    (drain : TrampolineDrain)
    (hnotOver0 : g.over = false)
    (hstep : g.emptyManaPools.step = .combatDamage)
    (hpend : g.emptyManaPools.pendingRegularCombatDamage = true)
    (hnotOver : (g.emptyManaPools.recordStepEnded .combatDamage).over = false) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .combatDamage).chainTask
        (.driver (.turnStep (.beginStepCont .combatDamage))) := by
  unfold stepTurnMachineWith
  have hne : (Step.combatDamage == Step.declareAttackers) = false := rfl
  have heq : (Step.combatDamage == Step.combatDamage) = true := rfl
  dsimp only
  simp only [hnotOver0, hstep, Step.next?, hne, heq, hpend, hnotOver,
    Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

/-- Turn-machine scheduling (supporting CR 702.4b / 510.4): when advancing out of `.combatDamage`
with `g1.pendingRegularCombatDamage = false`, `g1.pendingExtraSteps = #[]`, and
`g1.nextStepIsExtraCombat = false` (`g1 := g.emptyManaPools`, `g.over = false`),
`Game.stepTurnMachineWith g drain .advanceStep` proceeds to `.beginStepCont .endOfCombat`. -/
theorem stepTurnMachineWith_advanceStep_combatDamage_endOfCombat (g : Game)
    (drain : TrampolineDrain)
    (hnotOver0 : g.over = false)
    (hstep : g.emptyManaPools.step = .combatDamage)
    (hnoPend : g.emptyManaPools.pendingRegularCombatDamage = false)
    (hnoExtra : g.emptyManaPools.pendingExtraSteps = #[])
    (hnoExtraCombat : g.emptyManaPools.nextStepIsExtraCombat = false)
    (hnotOver : (g.emptyManaPools.recordStepEnded .combatDamage).over = false) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .combatDamage).chainTask
        (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  unfold stepTurnMachineWith
  have hne : (Step.combatDamage == Step.declareAttackers) = false := rfl
  have hupk : (Step.combatDamage == Step.upkeep) = false := rfl
  have heoc : (Step.combatDamage == Step.endOfCombat) = false := rfl
  have hph : (Phase.combat != Phase.combat) = false := rfl
  dsimp only
  simp only [hnotOver0, hstep, Step.next?, hne, hupk, heoc, hnoPend, hnoExtra, hnoExtraCombat, Array.back?_empty,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnotOver, Step.phase, hph]

/-- Turn-machine dispatch (CR 510.1): when `g.over = false`, entering `.beginStepBody .combatDamage`
dispatches directly to `Game.beginCombatDamageAssignmentWith` after logging the step header. -/
theorem stepTurnMachineWith_beginStepBody_combatDamage (g : Game) (drain : TrampolineDrain)
    (hnotOver : g.over = false) :
    g.stepTurnMachineWith drain (.beginStepBody .combatDamage) =
      (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.combatDamage} —").beginCombatDamageAssignmentWith
        drain := by
  unfold stepTurnMachineWith
  simp only [hnotOver, Bool.false_eq_true, ↓reduceIte]

end Game
end Mtg.Engine
