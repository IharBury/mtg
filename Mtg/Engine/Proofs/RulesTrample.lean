import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.RulesCombat
import Mtg.Engine.Proofs.RulesTrampleLayer6

/-!
# CR 702.19 Trample Combat-Assignment Proofs (`Mtg.Engine.Proofs.RulesTrample`)

Re-exports `Mtg.Engine.Proofs.RulesTrampleLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves attacking-only
scope, excess combat-damage assignment validation, and default trample assignment
(`Game/Combat.lean`, `Proofs/RulesCombat.lean`).

Scope note: Trample over planeswalkers (CR 702.19c, 702.19e, second sentence of 702.19g) and
attacking battles (CR 310) are not modeled in `Mtg.Engine`.
-/

namespace Mtg.Engine
namespace Game

private theorem objectId_beq_iff_trample (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem list_foldl_int_shift_tr {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init =
      init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

private theorem list_foldl_int_nonneg_tr {α : Type} (xs : List α) (f : α → Int) (init : Int)
    (hinit : 0 ≤ init) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · have := hf x List.mem_cons_self; omega
    · intro y hy; exact hf y (List.mem_cons_of_mem _ hy)

private theorem list_foldl_int_ge_of_mem_tr {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀ x ∈ xs, 0 ≤ f x) {a : α} (ha : a ∈ xs) :
    f a ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [list_foldl_int_shift_tr rest f (f x)]
    rcases List.mem_cons.mp ha with rfl | hrest
    · have hrestNn := list_foldl_int_nonneg_tr rest f 0 (Int.le_refl 0)
        (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      omega
    · have hxNn := hf x List.mem_cons_self
      have hrec := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hrest
      omega

/-! ### 5. CR 702.19a / CR 510.1a,d — Attacking-Only Scope (No Effect When Blocking) -/

/-- CR 702.19a / 510.1d: Blocking creatures (`forAttackers = false`) can never assign combat
damage to a defending player or planeswalker, regardless of `g.hasTrample source`. -/
theorem canAssignCombatDamageToDefendingPlayer_blocking_false (g : Game)
    (source : GameObject) :
    g.canAssignCombatDamageToDefendingPlayer source false = false := rfl

/-- CR 702.19a / 510.1d: For a blocking creature (`forAttackers = false`),
`Game.combatDamageToAssign` depends solely on `g.creaturesBlockedBy source` and
`g.combatDamageAmount source`, independently of `g.hasTrample source`. -/
theorem combatDamageToAssign_blocking_eq (g : Game) (source : GameObject) :
    g.combatDamageToAssign source false =
      if (g.creaturesBlockedBy source).isEmpty then 0 else g.combatDamageAmount source := by
  unfold combatDamageToAssign legalCombatDamageRecipients
    canAssignCombatDamageToDefendingPlayer
  simp

/-- CR 702.19a / 510.1d: A blocking creature (`forAttackers = false`) cannot assign positive
combat damage to a player or planeswalker (`0 < asgn.toPlayer`), even if `g.hasTrample src = true`. -/
theorem checkCombatAssignment_blocking_rejects_toPlayer_pos (g : Game)
    (asgn : CreatureCombatAssignment) (batch : Array CreatureCombatAssignment)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn false batch ≠ .ok () := by
  intro hok
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, hzero, _⟩
  omega

/-- CR 702.19a / 510.1a,d: Blocking combat damage validation (`forAttackers = false`) never
consults `Game.hasTrample`; an assignment is legal iff `src` is a blocking creature on the
battlefield, `asgn.toPlayer = 0`, recipients are non-negative duplicate-free entries in
`g.creaturesBlockedBy src`, and `creatureDamageTotal asgn` matches `0` (when no blocked
attackers remain) or `g.combatDamageAmount src`. -/
theorem checkCombatAssignment_blocking_iff (g : Game)
    (asgn : CreatureCombatAssignment) (batch : Array CreatureCombatAssignment) :
    g.checkCombatAssignment asgn false batch = .ok () ↔
      ∃ src,
        g.findObject? asgn.source = some src ∧
        src.isOnBattlefield = true ∧
        (∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2) ∧
        (asgn.toCreatures.toList.map Prod.fst).Nodup ∧
        (∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.creaturesBlockedBy src, r.id = entry.1) ∧
        src.status.blocking.isEmpty = false ∧
        asgn.toPlayer = 0 ∧
        (if (g.creaturesBlockedBy src).isEmpty then creatureDamageTotal asgn = 0
         else creatureDamageTotal asgn = g.combatDamageAmount src) := by
  rw [checkCombatAssignment_ok_iff]
  unfold CombatAssignmentValid
  simp only [Bool.false_eq_true, ↓reduceIte, legalCombatDamageRecipients]
  constructor
  · rintro ⟨src, hfind, hbf, _, hnn, hnd, hrec, hblk, htp, htot⟩
    exact ⟨src, hfind, hbf, hnn, hnd, hrec, hblk, htp, htot⟩
  · rintro ⟨src, hfind, hbf, hnn, hnd, hrec, hblk, htp, htot⟩
    exact ⟨src, hfind, hbf, by omega, hnn, hnd, hrec, hblk, htp, htot⟩

/-- CR 702.19a / 510.1d: `Game.defaultCombatAssignment` for a blocking creature
(`forAttackers = false`) assigns `toPlayer := 0` and sends all combat damage to the first
blocked attacker (or none if empty), independently of `g.hasTrample source`. -/
theorem defaultCombatAssignment_blocking_eq (g : Game) (source : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.defaultCombatAssignment source false already =
      if h : 0 < (g.creaturesBlockedBy source).size then
        { source := source.id
          toCreatures := #[(((g.creaturesBlockedBy source)[0]'h).id, g.combatDamageAmount source)] }
      else
        { source := source.id } := by
  unfold defaultCombatAssignment
  simp

/-- CR 702.19a / 510.1d: `Game.needsCombatDamageChoice` for blocking creatures
(`forAttackers = false`) depends only on `creaturesAssigningCombatDamage g false`,
`combatDamageAmount`, and having at least two blocked attackers, independently of
`Game.hasTrample`. -/
theorem needsCombatDamageChoice_blocking_eq (g : Game) :
    g.needsCombatDamageChoice false =
      (g.creaturesAssigningCombatDamage false).any (fun o =>
        decide (g.combatDamageAmount o > 0) &&
          decide ((g.creaturesBlockedBy o).size ≥ 2)) := by
  unfold needsCombatDamageChoice legalCombatDamageRecipients
  simp

/-! ### 6. CR 702.19b,d,f / CR 506.4c / CR 510.1a,c,e / CR 702.2c / CR 800.4e — Attacking Assignment -/

/-- CR 702.19b,d: An attacking creature with trample and a live attack destination can assign
combat damage to the player or planeswalker it is attacking, even while blocked. -/
theorem canAssignCombatDamageToDefendingPlayer_of_trample (g : Game) (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = true)
    (htr : g.hasTrample source = true) :
    g.canAssignCombatDamageToDefendingPlayer source true = true := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hlive, htr]

/-- CR 510.1c / 702.19b,d: A blocked attacking creature without trample and without a CR 609.4
`"assign combat damage as though it weren't blocked"` override cannot assign combat damage to
the defending player or planeswalker. -/
theorem canAssignCombatDamageToDefendingPlayer_blocked_false_without_trample (g : Game)
    (source : GameObject)
    (hblk : source.status.blocked = true)
    (htr : g.hasTrample source = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked source = false) :
    g.canAssignCombatDamageToDefendingPlayer source true = false := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hblk, htr, hbyp]

/-- CR 506.4c / 702.19f / 800.4e: Without a live attack destination (`hasLiveAttackDestination = false`),
an attacking creature cannot assign combat damage to a defending player or planeswalker, even
with trample. -/
theorem canAssignCombatDamageToDefendingPlayer_false_of_no_live_dest (g : Game)
    (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = false) :
    g.canAssignCombatDamageToDefendingPlayer source true = false := by
  unfold canAssignCombatDamageToDefendingPlayer
  simp [hlive]

/-- CR 702.19d: An attacking creature with trample and a live attack destination assigns its
full `combatDamageAmount` in `Game.combatDamageToAssign` (even when blocked with no remaining
blockers). -/
theorem combatDamageToAssign_trample_blocked_no_blockers (g : Game) (source : GameObject)
    (hlive : g.hasLiveAttackDestination source = true)
    (htr : g.hasTrample source = true) :
    g.combatDamageToAssign source true = g.combatDamageAmount source := by
  unfold combatDamageToAssign
  rw [canAssignCombatDamageToDefendingPlayer_of_trample g source hlive htr]
  simp

/-- CR 510.1c: A blocked attacking creature without trample (and without
`creatureMayAssignDamageAsUnblocked`) that has no remaining blockers assigns `0` combat damage. -/
theorem combatDamageToAssign_blocked_no_blockers_without_trample (g : Game) (source : GameObject)
    (hblk : source.status.blocked = true)
    (hemp : (g.blockersOf source.id).isEmpty = true)
    (htr : g.hasTrample source = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked source = false) :
    g.combatDamageToAssign source true = 0 := by
  unfold combatDamageToAssign legalCombatDamageRecipients
  rw [canAssignCombatDamageToDefendingPlayer_blocked_false_without_trample g source hblk htr hbyp]
  simp [hemp]

/-- CR 506.4c / 702.19f / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, it assigns `0` combat damage even if it has trample. -/
theorem combatDamageToAssign_no_blockers_no_live_dest (g : Game) (source : GameObject)
    (hemp : (g.blockersOf source.id).isEmpty = true)
    (hlive : g.hasLiveAttackDestination source = false) :
    g.combatDamageToAssign source true = 0 := by
  unfold combatDamageToAssign legalCombatDamageRecipients
  rw [canAssignCombatDamageToDefendingPlayer_false_of_no_live_dest g source hlive]
  simp [hemp]

/-- CR 506.4c / 702.19f: When an attacking creature targets a planeswalker that has been removed
from combat (`removedFromCombatThisCombat pwId = true`), `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_removed_planeswalker (g : Game) (source : GameObject)
    (pwId : ObjectId)
    (htgt : source.status.attackingTarget = some (.planeswalker pwId))
    (hrem : g.removedFromCombatThisCombat pwId = true) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp [htgt, hrem]

/-- CR 506.4c / 702.19f: When an attacking creature targets a planeswalker that is no longer
on the battlefield (or absent from `g`), `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_missing_planeswalker (g : Game) (source : GameObject)
    (pwId : ObjectId)
    (htgt : source.status.attackingTarget = some (.planeswalker pwId))
    (hnotBf : ∀ pw, g.findObject? pwId = some pw → pw.isOnBattlefield = false) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp only [htgt]
  cases hf : g.findObject? pwId with
  | none => simp
  | some pw => simp [hnotBf pw hf]

/-- CR 800.4e: When an attacking creature targets a player who is no longer a living opponent of
the attacker's controller, `hasLiveAttackDestination` is `false`. -/
theorem hasLiveAttackDestination_false_of_departed_player (g : Game) (source : GameObject)
    (p : PlayerId)
    (htgt : source.status.attackingTarget = some (.player p))
    (hnotOpp : g.isLivingOpponentOf ((g.controllerOf source).getD g.activePlayer) p = false) :
    g.hasLiveAttackDestination source = false := by
  unfold hasLiveAttackDestination
  simp [htgt, hnotOpp]

/-- CR 702.19b / 510.1e: `damageAssignedTo batch id` is at least the damage assigned to `id` by
any single assignment `a ∈ batch`, provided all assignments in `batch` are non-negative. -/
theorem damageAssignedTo_ge_of_mem_batch_nonneg
    (batch : Array CreatureCombatAssignment) (id : ObjectId)
    (hnn : ∀ a ∈ batch, ∀ p ∈ a.toCreatures, 0 ≤ p.2)
    {a : CreatureCombatAssignment} (ha : a ∈ batch) :
    a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0 ≤
      damageAssignedTo batch id := by
  unfold damageAssignedTo
  let f : CreatureCombatAssignment → Int := fun x =>
    x.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0
  have hf_nn : ∀ x ∈ batch.toList, 0 ≤ f x := by
    intro x hx
    have hx' : x ∈ batch := Array.mem_toList_iff.mp hx
    dsimp only [f]
    rw [← Array.foldl_toList]
    have hstep : ∀ (ps : List (ObjectId × Int)) (init : Int),
        0 ≤ init → (∀ p ∈ ps, 0 ≤ p.2) →
        0 ≤ ps.foldl (fun n (tid, amt) => if tid == id then n + amt else n) init := by
      intro ps
      induction ps with
      | nil => intro init hi _; exact hi
      | cons p rest ih =>
        intro init hi hp
        rcases p with ⟨tid, amt⟩
        simp only [List.foldl_cons]
        apply ih
        · split
          · have := hp (tid, amt) List.mem_cons_self; dsimp only at this; omega
          · exact hi
        · intro q hq; exact hp q (List.mem_cons_of_mem _ hq)
    exact hstep x.toCreatures.toList 0 (Int.le_refl 0)
      (fun p hp => hnn x hx' p (Array.mem_toList_iff.mp hp))
  change f a ≤ batch.foldl (fun acc x => acc + f x) 0
  rw [← Array.foldl_toList]
  exact list_foldl_int_ge_of_mem_tr batch.toList f hf_nn (Array.mem_toList_iff.mpr ha)

/-- CR 702.19b / 510.1e: For any two disjoint slices `b₁` and `b₂`, `damageAssignedTo` adds
their assigned combat damage to `id` (reflecting simultaneous lethal damage across multiple
attacking creatures in the same combat damage step). -/
theorem damageAssignedTo_append_trample (b₁ b₂ : Array CreatureCombatAssignment)
    (id : ObjectId) :
    damageAssignedTo (b₁ ++ b₂) id =
      damageAssignedTo b₁ id + damageAssignedTo b₂ id := by
  unfold damageAssignedTo
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact list_foldl_int_shift_tr b₂.toList
    (fun a => a.toCreatures.foldl (fun n p => if p.1 == id then n + p.2 else n) 0) _

/-- CR 702.19b / 510.1e: Once marked damage on `o` plus combat damage assigned to `o` across
`already` (from this creature and/or other creatures assigning in the same step) is at least
`g.lethalDamageStat o`, `Game.lethalRemaining o already fromDeathtouch = 0`. -/
theorem lethalRemaining_zero_of_marked_plus_assigned (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool := false)
    (hcov : g.lethalDamageStat o ≤ o.status.damage + damageAssignedTo already o.id) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  have hmax : max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 = 0 := by
    omega
  simp [hmax]

/-- CR 702.19b / 510.1e: Shared lethal across two disjoint assignment slices `b₁` and `b₂` in
the same combat damage step (`b₁ ++ b₂`) — once marked damage plus combined assigned damage
across `b₁` and `b₂` is at least `g.lethalDamageStat o`, `Game.lethalRemaining o (b₁ ++ b₂)` is `0`. -/
theorem lethalRemaining_zero_of_shared_batch (g : Game) (o : GameObject)
    (b₁ b₂ : Array CreatureCombatAssignment) (fromDeathtouch : Bool := false)
    (hcov : g.lethalDamageStat o ≤ o.status.damage + damageAssignedTo b₁ o.id + damageAssignedTo b₂ o.id) :
    g.lethalRemaining o (b₁ ++ b₂) fromDeathtouch = 0 := by
  apply lethalRemaining_zero_of_marked_plus_assigned
  rw [damageAssignedTo_append_trample]
  omega

/-- CR 702.19b / 510.1e / 702.2c: Exact characterization of `g.lethalRemaining o batch false ≤ 0`:
a blocker `o` has lethal damage assigned in `batch` iff its marked damage plus total assigned
damage in `batch` is at least `g.lethalDamageStat o`, OR some assignment in `batch` from a live
deathtouch source assigns positive combat damage to `o`. -/
theorem lethalRemaining_le_zero_iff (g : Game) (o : GameObject)
    (batch : Array CreatureCombatAssignment) :
    g.lethalRemaining o batch false ≤ 0 ↔
      g.lethalDamageStat o ≤ o.status.damage + damageAssignedTo batch o.id ∨
        ∃ a ∈ batch,
          (∃ p ∈ a.toCreatures, p.1 = o.id ∧ 0 < p.2) ∧
          ∃ src, g.findObject? a.source = some src ∧ g.hasDeathtouch src = true := by
  unfold lethalRemaining
  dsimp only
  let rem : Int := max (g.lethalDamageStat o - o.status.damage - damageAssignedTo batch o.id) 0
  let adt : Bool := batch.any (fun a =>
    a.toCreatures.any (fun (tid, amt) => tid == o.id && decide (amt > 0)) &&
      match g.findObject? a.source with
      | some src => g.hasDeathtouch src
      | none => false)
  have hrem_zero : (rem == 0) = true ↔
      g.lethalDamageStat o ≤ o.status.damage + damageAssignedTo batch o.id := by
    rw [beq_iff_eq]
    dsimp only [rem]
    omega
  have hadt_true : adt = true ↔
      ∃ a ∈ batch,
        (∃ p ∈ a.toCreatures, p.1 = o.id ∧ 0 < p.2) ∧
        ∃ src, g.findObject? a.source = some src ∧ g.hasDeathtouch src = true := by
    dsimp only [adt]
    rw [Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, hpred⟩
      simp only [Bool.and_eq_true] at hpred
      rcases hpred with ⟨hcr, hsrc⟩
      rw [Array.any_eq_true] at hcr
      rcases hcr with ⟨j, hj, hp⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hpid : (batch[i].toCreatures[j]).1 = o.id := (objectId_beq_iff_trample _ _).mp hp.1
      cases hf : g.findObject? batch[i].source with
      | none => rw [hf] at hsrc; cases hsrc
      | some src =>
        rw [hf] at hsrc
        exact ⟨batch[i], Array.getElem_mem hi,
          ⟨batch[i].toCreatures[j], Array.getElem_mem hj, hpid, hp.2⟩,
          ⟨src, hf, hsrc⟩⟩
    · rintro ⟨a, ha, ⟨p, hp, hpid, hpPos⟩, ⟨src, hfind, hdt⟩⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
      refine ⟨i, hi, ?_⟩
      simp only [Bool.and_eq_true, hfind, hdt, and_true]
      refine Array.any_eq_true.mpr ⟨j, hj, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(objectId_beq_iff_trample _ _).mpr hpid, hpPos⟩
  change (if ((rem == 0) || adt) = true then (0 : Int) else rem) ≤ 0 ↔ _
  by_cases hcond : ((rem == 0) || adt) = true
  · simp only [hcond, ↓reduceIte, Int.le_refl, true_iff]
    rcases Bool.or_eq_true_iff.mp hcond with hr | ha
    · exact Or.inl (hrem_zero.mp hr)
    · exact Or.inr (hadt_true.mp ha)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : (rem == 0) = false ∧ adt = false := by
      have hfalse := Bool.eq_false_iff.mpr hcond
      exact Bool.or_eq_false_iff.mp hfalse
    have hremPos : 0 < rem := by
      have hne : rem ≠ 0 := by intro h; exact Bool.noConfusion (hnot.1.symm.trans (beq_iff_eq.mpr h))
      have hnn : 0 ≤ rem := Int.le_max_right _ 0
      omega
    constructor
    · intro hle; omega
    · rintro (hcov | hex)
      · exact Bool.noConfusion (hnot.1.symm.trans (hrem_zero.mpr hcov))
      · exact Bool.noConfusion (hnot.2.symm.trans (hadt_true.mpr hex))

/-- CR 702.19b / 510.1e: If a blocker `o` has strictly less than lethal marked+assigned damage
and no live deathtouch source in `batch` assigns positive damage to `o`, then
`0 < g.lethalRemaining o batch false`. -/
theorem lethalRemaining_pos_of_insufficient_non_deathtouch (g : Game) (o : GameObject)
    (batch : Array CreatureCombatAssignment)
    (hshort : o.status.damage + damageAssignedTo batch o.id < g.lethalDamageStat o)
    (hnoDt : ∀ a ∈ batch, ∀ p ∈ a.toCreatures, p.1 = o.id → 0 < p.2 →
      ∀ src, g.findObject? a.source = some src → g.hasDeathtouch src = false) :
    0 < g.lethalRemaining o batch false := by
  by_cases hpos : 0 < g.lethalRemaining o batch false
  · exact hpos
  · exfalso
    have hle : g.lethalRemaining o batch false ≤ 0 := by omega
    rcases (lethalRemaining_le_zero_iff g o batch).mp hle with hcov | ⟨a, ha, ⟨p, hp, hpid, hpPos⟩, src, hf, hdt⟩
    · omega
    · have := hnoDt a ha p hp hpid hpPos src hf
      rw [this] at hdt
      cases hdt

/-- CR 702.19b / 506.4c / 510.1a,c,e / 800.4e (Necessity): When an attacking creature
has remaining blockers and no CR 609.4 `creatureMayAssignDamageAsUnblocked` override, any
accepted assignment with `0 < asgn.toPlayer` requires:
1. `g.hasTrample src = true`,
2. `g.hasLiveAttackDestination src = true`,
3. `creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src`, and
4. every blocker `b ∈ g.blockersOf src.id` has `g.lethalRemaining b batch ≤ 0`. -/
theorem checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    g.hasTrample src = true ∧
    g.hasLiveAttackDestination src = true ∧
    creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src ∧
    ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0 := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hbyp] at hrest
  rcases hrest with ⟨_, htot, hplayer⟩
  have hlive : g.hasLiveAttackDestination src = true := by
    cases hl : g.hasLiveAttackDestination src with
    | true => rfl
    | false =>
      simp only [hl, Bool.not_false, ↓reduceIte] at htot
      omega
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htot
  rcases hplayer hpos with ⟨hfalse, _, _⟩ | ⟨htr, hlethal⟩
  · cases hfalse
  · exact ⟨htr, hlive, htot, hlethal⟩

/-- CR 702.19b / 510.1c: Without trample (and without `creatureMayAssignDamageAsUnblocked`),
an attacking creature with remaining blockers cannot assign positive combat damage to the
defending player or planeswalker (`checkCombatAssignment ≠ .ok ()`). -/
theorem checkCombatAssignment_blocked_toPlayer_pos_rejected_without_trample
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  have hreq := checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    g src asgn batch hfind hne hbyp hpos hok
  rw [htr] at hreq
  cases hreq.1

/-- CR 702.19b: Even when an attacking creature has trample (and no
`creatureMayAssignDamageAsUnblocked` override), assigning positive combat damage to the
defending player or planeswalker is rejected whenever any blocking creature still has positive
`lethalRemaining` in `batch`. -/
theorem checkCombatAssignment_trample_toPlayer_pos_rejected_of_nonlethal_blocker
    (g : Game) (src b : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hb : b ∈ g.blockersOf src.id)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hnonlethal : 0 < g.lethalRemaining b batch) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  have hne : (g.blockersOf src.id).isEmpty = false := by
    obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hb
    unfold Array.isEmpty
    simp only [decide_eq_false_iff_not]
    omega
  have hreq := checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal
    g src asgn batch hfind hne hbyp hpos hok
  have hle := hreq.2.2.2 b hb
  omega

/-- CR 702.19b / 510.1a,c,e (Sufficiency): For a live attacking creature with trample and a
live attack destination, any non-negative duplicate-free assignment to its blockers whose total
(`creatureDamageTotal asgn + asgn.toPlayer`) equals `g.combatDamageAmount src` and that leaves
every blocker with `g.lethalRemaining b batch ≤ 0` is accepted by `Game.checkCombatAssignment`
(covering arbitrary splits of excess damage among blockers and the attacked player/planeswalker,
as well as lethal contributions from marked damage, other creatures in `batch`, or deathtouch). -/
theorem checkCombatAssignment_trample_excess_ok
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htoPlayerNn : 0 ≤ asgn.toPlayer)
    (htoCrNn : ∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2)
    (hnodup : (asgn.toCreatures.toList.map Prod.fst).Nodup)
    (hrec : ∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.blockersOf src.id, r.id = entry.1)
    (htot : creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src)
    (hlethal : ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0) :
    g.checkCombatAssignment asgn true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, htoPlayerNn, htoCrNn, hnodup, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrec
  · simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hlive,
      Bool.not_true, hatk, true_and]
    exact ⟨htot, fun _ => Or.inr ⟨htr, hlethal⟩⟩

/-- CR 702.19b / 510.1a,c (Optionality): An attacking creature with remaining blockers (whether
or not it has trample) need not assign any damage to the defending player or planeswalker
(`asgn.toPlayer = 0`) — it may legally assign all of its combat damage to its blocking creatures
without requiring lethal damage to every blocker (or while assigning excess damage to blockers
instead of trampling over). -/
theorem checkCombatAssignment_trample_zero_toPlayer_ok
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (htoPlayerZero : asgn.toPlayer = 0)
    (htoCrNn : ∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2)
    (hnodup : (asgn.toCreatures.toList.map Prod.fst).Nodup)
    (hrec : ∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.blockersOf src.id, r.id = entry.1)
    (htot : creatureDamageTotal asgn = g.combatDamageAmount src) :
    g.checkCombatAssignment asgn true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, by omega, htoCrNn, hnodup, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrec
  · simp only [↓reduceIte, legalCombatDamageRecipients, hne, Bool.false_eq_true, hatk, true_and]
    refine ⟨?_, fun hpos => by omega⟩
    cases hl : g.hasLiveAttackDestination src with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨htoPlayerZero, htot⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no live attack destination
(`g.hasLiveAttackDestination src = false` — for example, an attacked planeswalker was removed
from combat or the defending player left the game), assigning positive combat damage to
`asgn.toPlayer` is rejected even when `g.hasTrample src = true` (both with remaining blockers
and with zero remaining blockers). -/
theorem checkCombatAssignment_no_live_dest_rejects_toPlayer_pos
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hlive : g.hasLiveAttackDestination src = false)
    (hpos : 0 < asgn.toPlayer) :
    g.checkCombatAssignment asgn true batch ≠ .ok () := by
  intro hok
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hlive, Bool.not_false] at hrest
  rcases hrest with ⟨_, hbranch⟩
  cases hemp : (g.blockersOf src.id).isEmpty with
  | true =>
    simp only [hemp, ↓reduceIte] at hbranch
    rcases hbranch with ⟨_, htp⟩
    split at htp <;> omega
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hbranch
    omega

/-- CR 702.19d / 510.1a,c: If an attacking creature with trample has no remaining blockers and a
live attack destination (including when `src.status.blocked = true`), assigning all of
`g.combatDamageAmount src` to `toPlayer` (with empty `toCreatures`) is accepted by
`Game.checkCombatAssignment`. -/
theorem checkCombatAssignment_trample_blocked_no_blockers_ok
    (g : Game) (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hemp : (g.blockersOf src.id).isEmpty = true) :
    g.checkCombatAssignment
      { source := src.id, toCreatures := #[], toPlayer := g.combatDamageAmount src }
      true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, combatDamageAmount_nonneg g src,
    fun _ h => absurd h (Array.not_mem_empty _),
    List.nodup_nil,
    fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hatk, htr, hlive,
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, true_and]
  exact ⟨rfl, Or.inl trivial⟩

/-- CR 702.19d / 510.1a,c: For an attacking creature with trample, no remaining blockers, a live
attack destination, and no `creatureMayAssignDamageAsUnblocked` override (including when
`src.status.blocked = true`), every accepted assignment assigns empty `toCreatures` and
`asgn.toPlayer = g.combatDamageAmount src` (its entire combat damage must be assigned to the
attacked player or planeswalker). -/
theorem checkCombatAssignment_trample_blocked_no_blockers_toPlayer_eq
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hemp : (g.blockersOf src.id).isEmpty = true)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    asgn.toCreatures.size = 0 ∧ asgn.toPlayer = g.combatDamageAmount src := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, htr, hlive, hbyp,
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true] at hrest
  rcases hrest with ⟨_, hsz, htp | ⟨_, hfalse, _⟩⟩
  · exact ⟨hsz, htp⟩
  · cases hfalse

/-- CR 510.1c (Contrast with CR 702.19d): For a blocked attacking creature without trample
(and without `creatureMayAssignDamageAsUnblocked`) that has no remaining blockers, every
accepted assignment assigns `0` to `toPlayer` (and any nonzero `toPlayer` is rejected). -/
theorem checkCombatAssignment_blocked_no_blockers_without_trample_toPlayer_zero
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? asgn.source = some src)
    (hblk : src.status.blocked = true)
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hemp : (g.blockersOf src.id).isEmpty = true)
    (hok : g.checkCombatAssignment asgn true batch = .ok ()) :
    asgn.toCreatures.size = 0 ∧ asgn.toPlayer = 0 := by
  rw [checkCombatAssignment_ok_iff] at hok
  rcases hok with ⟨src', hfind', _, _, _, _, _, hrest⟩
  rw [hfind] at hfind'
  cases Option.some.inj hfind'
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hblk, htr, hbyp,
    Bool.not_false, Bool.and_true] at hrest
  exact hrest.2

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, assigning `{ source := src.id, toCreatures := #[], toPlayer := 0 }` is
accepted even with trample. -/
theorem checkCombatAssignment_no_blockers_no_live_dest_zero_ok
    (g : Game) (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (hlive : g.hasLiveAttackDestination src = false)
    (hemp : (g.blockersOf src.id).isEmpty = true) :
    g.checkCombatAssignment { source := src.id, toCreatures := #[], toPlayer := 0 }
      true batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, Int.le_refl 0,
    fun _ h => absurd h (Array.not_mem_empty _),
    List.nodup_nil,
    fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
  simp only [↓reduceIte, legalCombatDamageRecipients, hemp, hatk, hlive, Bool.not_false, true_and]
  exact ⟨rfl, by split <;> trivial⟩

/-- CR 510.1e: If `Game.checkCombatAssignmentBatch g forAttackers batch = .ok ()`, then every
individual assignment `a ∈ batch` passes `Game.checkCombatAssignment g a forAttackers batch`. -/
theorem checkCombatAssignmentBatch_ok_implies_mem_ok (g : Game) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment)
    (hok : g.checkCombatAssignmentBatch forAttackers batch = .ok ()) :
    ∀ a ∈ batch, g.checkCombatAssignment a forAttackers batch = .ok () := by
  unfold checkCombatAssignmentBatch at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · cases hok
  · rename_i v hloop
    cases v
    rw [← Array.forIn_toList] at hloop
    intro a ha
    have ha' : a ∈ batch.toList := Array.mem_toList_iff.mpr ha
    revert hloop
    revert ha'
    generalize batch.toList = xs
    induction xs with
    | nil => intro ha' _; cases ha'
    | cons x rest ih =>
      intro ha' hloop
      simp only [List.forIn_cons, bind, Except.bind] at hloop
      cases hx : g.checkCombatAssignment x forAttackers batch with
      | error e => rw [hx] at hloop; cases hloop
      | ok u =>
        cases u
        rw [hx] at hloop
        rcases List.mem_cons.mp ha' with rfl | hrest
        · exact hx
        · exact ih hrest hloop

/-- CR 510.1e / 702.19b: Lifting the necessity theorem to a full combat-damage assignment batch:
within any accepted attacking batch, any blocked creature with remaining blockers and no
`creatureMayAssignDamageAsUnblocked` override that assigns `0 < asgn.toPlayer` must have
trample, a live attack destination, and lethal damage assigned to every blocking creature. -/
theorem checkCombatAssignmentBatch_trample_toPlayer_pos_requires_trample_and_lethal
    (g : Game) (src : GameObject) (asgn : CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hmem : asgn ∈ batch)
    (hfind : g.findObject? asgn.source = some src)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false)
    (hpos : 0 < asgn.toPlayer)
    (hok : g.checkCombatAssignmentBatch true batch = .ok ()) :
    g.hasTrample src = true ∧
    g.hasLiveAttackDestination src = true ∧
    creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src ∧
    ∀ b ∈ g.blockersOf src.id, g.lethalRemaining b batch ≤ 0 :=
  checkCombatAssignment_blocked_toPlayer_pos_requires_trample_and_lethal g src asgn batch
    hfind hne hbyp hpos (checkCombatAssignmentBatch_ok_implies_mem_ok g true batch hok asgn hmem)

/-! ### 7. CR 702.19b,d,f / CR 510.1a,c — Default Trample Combat Damage Assignment -/

private theorem creatureDamageTotal_push_tr (tc : Array (ObjectId × Int)) (p : ObjectId × Int) :
    (tc.push p).foldl (fun acc x => acc + x.2) 0 =
      tc.foldl (fun acc x => acc + x.2) 0 + p.2 := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- CR 702.19b: One step of `trampleAssignStep` leaves non-negative remaining damage
and conserves total assigned-plus-remaining damage (`remaining' + total' = remaining + total`). -/
theorem trampleAssignStep_conservation (g : Game) (srcId : ObjectId) (hasDt : Bool)
    (remaining : Int) (tc : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject) :
    let res := trampleAssignStep g srcId hasDt (remaining, tc, already) b
    0 ≤ res.1 ∧
    res.1 + res.2.1.foldl (fun acc x => acc + x.2) 0 =
      remaining + tc.foldl (fun acc x => acc + x.2) 0 := by
  dsimp only [trampleAssignStep]
  rw [creatureDamageTotal_push_tr]
  constructor
  · omega
  · omega

/-- CR 702.19b: For a single blocker `b`, a trample attacker with a live attack destination
produces the exact closed-form default assignment:
`toCreatures = #[(b.id, min dmg need)]` and `toPlayer = dmg - min dmg need`, where
`need = g.lethalRemaining b already (g.hasDeathtouch src)`. -/
theorem defaultCombatAssignment_trample_single_blocker (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true) :
    let dmg := g.combatDamageAmount src
    let need := g.lethalRemaining b already (g.hasDeathtouch src)
    let amt := min dmg need
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, amt)]
        toPlayer := dmg - amt } := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htr, hlive]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte]
  have hfold :
      #[b].foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
          (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)),
          #[(b.id, min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)))],
          already.push {
            source := src.id
            toCreatures := #[(b.id, min (g.combatDamageAmount src)
              (g.lethalRemaining b already (g.hasDeathtouch src)))] }) := by
    rw [← Array.foldl_toList]
    rfl
  simp only [hfold]

/-- CR 702.19b: Single-blocker excess-damage corollary — when the trample attacker's combat
damage is at least `need := g.lethalRemaining b already (g.hasDeathtouch src)`,
`defaultCombatAssignment` assigns `need` to `b` and `dmg - need` to the attacked player or
planeswalker. -/
theorem defaultCombatAssignment_trample_single_blocker_excess (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hexcess : g.lethalRemaining b already (g.hasDeathtouch src) ≤ g.combatDamageAmount src) :
    let dmg := g.combatDamageAmount src
    let need := g.lethalRemaining b already (g.hasDeathtouch src)
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, need)]
        toPlayer := dmg - need } := by
  rw [defaultCombatAssignment_trample_single_blocker g src b already hblk htr hlive]
  have hmin : min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) =
      g.lethalRemaining b already (g.hasDeathtouch src) := by omega
  simp [hmin]

/-- CR 702.19b: Single-blocker shortfall corollary — when the trample attacker's combat damage
does not exceed `need := g.lethalRemaining b already (g.hasDeathtouch src)`,
`defaultCombatAssignment` assigns all `dmg` to `b` and `0` to the attacked player or
planeswalker. -/
theorem defaultCombatAssignment_trample_single_blocker_short (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hshort : g.combatDamageAmount src ≤ g.lethalRemaining b already (g.hasDeathtouch src)) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, g.combatDamageAmount src)]
        toPlayer := 0 } := by
  rw [defaultCombatAssignment_trample_single_blocker g src b already hblk htr hlive]
  have hmin : min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) =
      g.combatDamageAmount src := by omega
  simp [hmin]

/-- CR 702.19f / 506.4c / 800.4e: For a single blocker `b` when the trample attacker has no
live attack destination (`hasLiveAttackDestination = false`), `defaultCombatAssignment` assigns
all `combatDamageAmount src` to `b` and `0` to `toPlayer`. -/
theorem defaultCombatAssignment_trample_single_blocker_no_live_dest (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, g.combatDamageAmount src)]
        toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htr, hlive, Bool.false_eq_true]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte]
  have hfold :
      #[b].foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
          (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)),
          #[(b.id, min (g.combatDamageAmount src)
            (g.lethalRemaining b already (g.hasDeathtouch src)))],
          already.push {
            source := src.id
            toCreatures := #[(b.id, min (g.combatDamageAmount src)
              (g.lethalRemaining b already (g.hasDeathtouch src)))] }) := by
    rw [← Array.foldl_toList]
    rfl
  simp only [hfold]
  have hsum :
      min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src)) +
        (g.combatDamageAmount src -
          min (g.combatDamageAmount src) (g.lethalRemaining b already (g.hasDeathtouch src))) =
        g.combatDamageAmount src := by omega
  simp [hsum]

/-- CR 702.19d: When a trample attacker has no remaining blockers and a live attack destination,
`defaultCombatAssignment` assigns all `combatDamageAmount src` to `toPlayer` (even when
`src.status.blocked = true`). -/
theorem defaultCombatAssignment_trample_blocked_no_blockers (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hemp : g.blockersOf src.id = #[])
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := g.combatDamageAmount src } := by
  unfold defaultCombatAssignment
  simp [hemp, htr, hlive]

/-- CR 510.1c (Contrast with CR 702.19d): When a blocked attacker without trample (and without
`creatureMayAssignDamageAsUnblocked`) has no remaining blockers, `defaultCombatAssignment`
assigns `0` damage (`toCreatures = #[]`, `toPlayer = 0`). -/
theorem defaultCombatAssignment_blocked_no_blockers_without_trample (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : src.status.blocked = true)
    (hemp : g.blockersOf src.id = #[])
    (htr : g.hasTrample src = false)
    (hbyp : g.creatureMayAssignDamageAsUnblocked src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp [hblk, hemp, htr, hbyp]

/-- CR 702.19f / 506.4c / 800.4e: When an attacking creature has no remaining blockers and no
live attack destination, `defaultCombatAssignment` assigns `0` damage (`toPlayer = 0`) even
when `g.hasTrample src = true`. -/
theorem defaultCombatAssignment_no_blockers_no_live_dest (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hemp : g.blockersOf src.id = #[])
    (hlive : g.hasLiveAttackDestination src = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := #[], toPlayer := 0 } := by
  unfold defaultCombatAssignment
  simp [hemp, hlive]

/-- CR 702.19f / 506.4c / 800.4e: Whenever an attacking creature has no live attack destination
(`hasLiveAttackDestination = false`), `Game.defaultCombatAssignment` assigns `toPlayer = 0`
regardless of the number of blockers and regardless of `g.hasTrample src`. -/
theorem defaultCombatAssignment_no_live_dest_toPlayer_zero (g : Game)
    (src : GameObject) (already : Array CreatureCombatAssignment)
    (hlive : g.hasLiveAttackDestination src = false) :
    (g.defaultCombatAssignment src true already).toPlayer = 0 := by
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hlive, Bool.false_eq_true, Bool.not_false, Bool.or_true]
  split
  · split <;> rfl
  · rfl

/-- CR 702.19b,d,f / 510.1a,c: For any live attacking trample creature with duplicate-free
blockers (arbitrary count, live or removed attack destination), `Game.defaultCombatAssignment`
produces an assignment accepted by `Game.checkCombatAssignment` in any non-negative batch
extending `already` with that assignment. -/
theorem defaultCombatAssignment_trample_ok (g : Game) (src : GameObject)
    (already batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (_htr : g.hasTrample src = true)
    (hnodupBlockers : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (hbatch : ∃ tail : Array CreatureCombatAssignment,
      batch = already ++ #[g.defaultCombatAssignment src true already] ++ tail ∧
      (∀ a ∈ already, ∀ p ∈ a.toCreatures, 0 ≤ p.2) ∧
      (∀ a ∈ tail, ∀ p ∈ a.toCreatures, 0 ≤ p.2)) :
    g.checkCombatAssignment (g.defaultCombatAssignment src true already) true batch = .ok () :=
  defaultCombatAssignment_ok g src true already batch hfind hbf hatk
    (fun _ => hnodupBlockers) hbatch

end Game
end Mtg.Engine
