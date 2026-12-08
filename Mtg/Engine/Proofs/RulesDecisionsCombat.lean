import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.StateBasedActions

/-!
# SBA, Decisions & Combat Assignment Contracts (`Mtg.Engine.Proofs.RulesDecisionsCombat`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 7 covering:
- `Game.StateBasedActions`: `defaultLegendToKeep_mem`, `legendRuleGroups_size_ge_two`
- `Game.Decisions`: `uniqueObjectIds_iff_nodup`, `isPermutation_iff_perm`,
  `isPermutation_iff_perm_of_nodup`, `checkLookedPiles_ok_iff`,
  `scryLookedIds_mem_hasObject`, `checkLookedPiles_top_hasObject`
- `Game.Combat` / `Game.CombatAssignment`: `combatNoDupRecipientsList_iff_nodup`,
  `combatDamageAmount_nonneg`, `lethalRemaining_nonneg`, declarative
  `CombatAssignmentValid` (CR 510.1a–d / 702.19b), `checkCombatAssignment_ok_iff`,
  and `defaultCombatAssignment_ok`.
-/

namespace Mtg.Engine
namespace Game

private local instance instLawfulBEqObjectIdRDC : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdRDC : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private theorem except_error_eq_ok_iff {ε α : Type} {e : ε} {a : α} {P : Prop} :
    ((Except.error e : Except ε α) = Except.ok a ↔ P) ↔ ¬P :=
  Iff.intro (fun h hp => nomatch h.mpr hp)
    (fun hnp => Iff.intro (fun h => nomatch h) (fun hp => absurd hp hnp))

private theorem mem_of_mem_extract {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (h : x ∈ xs.extract start stop) : x ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_extract]
  exact Array.getElem_mem (by rw [Array.size_extract] at hi; omega)

/-! ### 1. `StateBasedActions`: Legend-Rule Contracts -/

theorem defaultLegendToKeep_mem (g : Game) (ids : Array ObjectId) (h : 0 < ids.size) :
    g.defaultLegendToKeep ids h ∈ ids := by
  unfold defaultLegendToKeep
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List ObjectId) (acc : ObjectId),
      acc ∈ ids → (∀ x ∈ xs, x ∈ ids) →
      xs.foldl (fun best id =>
        match g.findObject? best, g.findObject? id with
        | some a, some b => if b.timestamp ≥ a.timestamp then id else best
        | _, some _ => id
        | _, none => best) acc ∈ ids := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x rest ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      apply ih
      · have hx : x ∈ ids := hall x List.mem_cons_self
        cases g.findObject? acc <;> cases g.findObject? x
        all_goals first | exact hacc | exact hx | (dsimp only; split <;> assumption)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
  exact hfold ids.toList (ids[0]'h) (Array.getElem_mem h)
    (fun x hx => Array.mem_toList_iff.mp hx)

theorem legendRuleGroups_size_ge_two (g : Game)
    (onlyIds : Option (Array ObjectId) := none) :
    ∀ entry ∈ g.legendRuleGroups onlyIds, 2 ≤ entry.2.2.size := by
  have hplayer : ∀ (p : PlayerId) (legs : Array GameObject),
      ∀ entry ∈ (legs.foldl (fun (acc : Array String × Array (PlayerId × String × Array ObjectId)) o =>
        let nm := g.name o
        if acc.1.contains nm then (acc.1, acc.2)
        else
          let group := legs.filter (fun x => g.name x == nm)
          let out' := if group.size ≥ 2 then acc.2.push (p, nm, group.map (·.id)) else acc.2
          (acc.1.push nm, out')) (#[], #[])).2, 2 ≤ entry.2.2.size := by
    intro p legs
    rw [← Array.foldl_toList]
    have hfold : ∀ (xs : List GameObject) (init : Array String × Array (PlayerId × String × Array ObjectId)),
        (∀ entry ∈ init.2, 2 ≤ entry.2.2.size) →
        ∀ entry ∈ (xs.foldl (fun (acc : Array String × Array (PlayerId × String × Array ObjectId)) o =>
          let nm := g.name o
          if acc.1.contains nm then (acc.1, acc.2)
          else
            let group := legs.filter (fun x => g.name x == nm)
            let out' := if group.size ≥ 2 then acc.2.push (p, nm, group.map (·.id)) else acc.2
            (acc.1.push nm, out')) init).2, 2 ≤ entry.2.2.size := by
      intro xs
      induction xs with
      | nil => intro init hinit; exact hinit
      | cons o rest ih =>
        intro init hinit
        simp only [List.foldl_cons]
        apply ih
        intro entry hentry
        split at hentry
        · exact hinit entry hentry
        · dsimp only at hentry
          split at hentry
          · rename_i hge
            rcases Array.mem_push.mp hentry with hold | rfl
            · exact hinit entry hold
            · simpa [Array.size_map] using hge
          · exact hinit entry hentry
    exact hfold legs.toList (#[], #[]) (by intro _ h; simp at h)
  unfold legendRuleGroups
  rw [← Array.foldl_toList]
  have houter : ∀ (ps : List PlayerId) (init : Array (PlayerId × String × Array ObjectId)),
      (∀ entry ∈ init, 2 ≤ entry.2.2.size) →
      ∀ entry ∈ ps.foldl (fun out p =>
        let legs := (g.legendaryPermanentsOf p).filter (fun o =>
          !g.legendRuleExemptForObject p o &&
            match onlyIds with
            | some ids => ids.contains o.id
            | none => true)
        out ++ (legs.foldl (fun (acc : Array String × Array (PlayerId × String × Array ObjectId)) o =>
          let nm := g.name o
          if acc.1.contains nm then (acc.1, acc.2)
          else
            let group := legs.filter (fun x => g.name x == nm)
            let out' := if group.size ≥ 2 then acc.2.push (p, nm, group.map (·.id)) else acc.2
            (acc.1.push nm, out')) (#[], #[])).2) init, 2 ≤ entry.2.2.size := by
    intro ps
    induction ps with
    | nil => intro init hinit; exact hinit
    | cons p rest ih =>
      intro init hinit
      simp only [List.foldl_cons]
      apply ih
      intro entry hentry
      rcases Array.mem_append.mp hentry with hold | hnew
      · exact hinit entry hold
      · exact hplayer p _ entry hnew
  exact houter _ #[] (by intro _ h; simp at h)

/-! ### 2. `Decisions`: Uniqueness, Permutation & Looked-Piles Contracts -/

theorem uniqueObjectIdsList_iff_nodup (xs : List ObjectId) :
    uniqueObjectIdsList xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [uniqueObjectIdsList]
  | cons x rest ih =>
    simp [uniqueObjectIdsList, List.nodup_cons, ih]

theorem uniqueObjectIds_iff_nodup (ids : Array ObjectId) :
    uniqueObjectIds ids = true ↔ ids.toList.Nodup :=
  uniqueObjectIdsList_iff_nodup ids.toList

private theorem list_perm_of_nodup_subset_length {α : Type} [DecidableEq α]
    {a b : List α} (hnd : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) (hlen : a.length = b.length) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hxb : x ∈ b := hsub x List.mem_cons_self
    obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hxb
    have hperm_b : (x :: (b1 ++ b2)).Perm (b1 ++ x :: b2) :=
      (List.perm_middle (a := x) (l₁ := b1) (l₂ := b2)).symm
    have hlen' : rest.length = (b1 ++ b2).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    have hsub' : ∀ y ∈ rest, y ∈ b1 ++ b2 := by
      intro y hy
      have hyb : y ∈ b1 ++ x :: b2 := hsub y (List.mem_cons_of_mem x hy)
      rcases List.mem_append.mp hyb with h1 | h2
      · exact List.mem_append_left b2 h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact False.elim (hnd.1 hy)
        · exact List.mem_append_right b1 h2'
    exact (List.Perm.cons x (ih hnd.2 hsub' hlen')).trans hperm_b

theorem isPermutation_iff_perm (a b : Array ObjectId) :
    isPermutation a b = true ↔ a.toList.Nodup ∧ a.toList.Perm b.toList := by
  unfold isPermutation
  simp only [Bool.and_eq_true, beq_iff_eq, uniqueObjectIds_iff_nodup, Array.all_eq_true_iff_forall_mem,
    Array.contains_iff_mem]
  constructor
  · rintro ⟨⟨hsz, hnd⟩, hsub⟩
    refine ⟨hnd, list_perm_of_nodup_subset_length hnd ?_ ?_⟩
    · intro x hx
      exact Array.mem_toList_iff.mpr (hsub x (Array.mem_toList_iff.mp hx))
    · simpa using hsz
  · rintro ⟨hnd, hperm⟩
    refine ⟨⟨?_, hnd⟩, ?_⟩
    · have hlen := hperm.length_eq
      simpa using hlen
    · intro x hx
      exact Array.mem_toList_iff.mp (hperm.subset (Array.mem_toList_iff.mpr hx))

theorem isPermutation_iff_perm_of_nodup {a b : Array ObjectId} (hb : b.toList.Nodup) :
    isPermutation a b = true ↔ a.toList.Perm b.toList := by
  rw [isPermutation_iff_perm]
  exact ⟨fun h => h.2, fun hp => ⟨hp.nodup_iff.mpr hb, hp⟩⟩

theorem checkLookedPiles_ok_iff (g : Game) (p q : PlayerId) (count : Nat)
    (top rest : Array ObjectId) (verb rule : String) :
    g.checkLookedPiles p q count top rest verb rule = .ok () ↔
      p = q ∧ (top ++ rest).toList.Nodup ∧
      (top ++ rest).toList.Perm (g.scryLookedIds p count).toList := by
  unfold checkLookedPiles
  by_cases hpq : p = q
  · subst hpq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, true_and]
    by_cases hnd : uniqueObjectIds (top ++ rest) = true
    · simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hperm : isPermutation (top ++ rest) (g.scryLookedIds p count) = true
      · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact (isPermutation_iff_perm (top ++ rest) (g.scryLookedIds p count)).mp hperm
      · simp only [hperm, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          except_error_eq_ok_iff]
        intro ⟨hndL, hpL⟩
        exact hperm ((isPermutation_iff_perm _ _).mpr ⟨hndL, hpL⟩)
    · simp only [hnd, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        except_error_eq_ok_iff]
      intro ⟨hndL, _⟩
      exact hnd ((uniqueObjectIds_iff_nodup _).mpr hndL)
  · have hbne : (p != q) = true := bne_iff_ne.mpr hpq
    simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      except_error_eq_ok_iff]
    intro h
    exact hpq h.1

theorem scryLookedIds_mem_hasObject {g : Game} (hinv : g.CoreInv) (p : PlayerId) (count : Nat)
    {id : ObjectId} (hid : id ∈ g.scryLookedIds p count) :
    g.HasObject id := by
  unfold scryLookedIds at hid
  dsimp only at hid
  have hmemLib : id ∈ (((g.findPlayer? p).map (·.library)).getD #[]) :=
    mem_of_mem_extract hid
  cases hf : g.findPlayer? p with
  | none =>
    simp [hf] at hmemLib
  | some pl =>
    simp only [hf, Option.map_some, Option.getD_some] at hmemLib
    unfold findPlayer? at hf
    split at hf
    · rename_i hp
      simp only [Option.some.injEq] at hf
      subst hf
      exact (hinv.ownedZonesIntegrity g.players[p.idx] (Array.getElem_mem hp)).1 id hmemLib
    · cases hf

theorem checkLookedPiles_top_hasObject {g : Game} (hinv : g.CoreInv)
    {p q : PlayerId} {count : Nat} {top rest : Array ObjectId} {verb rule : String}
    (hok : g.checkLookedPiles p q count top rest verb rule = .ok ()) :
    ∀ id ∈ top, g.HasObject id := by
  have ⟨_, _, hperm⟩ := (checkLookedPiles_ok_iff g p q count top rest verb rule).mp hok
  intro id hid
  have hmemApp : id ∈ (top ++ rest).toList := by
    rw [Array.toList_append]
    exact List.mem_append_left rest.toList (Array.mem_toList_iff.mpr hid)
  have hmemScry : id ∈ g.scryLookedIds p count :=
    Array.mem_toList_iff.mp (hperm.subset hmemApp)
  exact scryLookedIds_mem_hasObject hinv p count hmemScry

/-! ### 3. `Combat` & `CombatAssignment`: CR 510.1a–d & 702.19b Contracts -/

theorem combatNoDupRecipientsList_iff_nodup (xs : List ObjectId) :
    combatNoDupRecipientsList xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [combatNoDupRecipientsList]
  | cons x rest ih =>
    simp [combatNoDupRecipientsList, List.nodup_cons, ih]

theorem combatDamageAmount_nonneg (g : Game) (src : GameObject) :
    0 ≤ g.combatDamageAmount src := by
  unfold combatDamageAmount
  dsimp only
  exact Int.le_max_right _ 0

theorem lethalRemaining_nonneg (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool := false) :
    0 ≤ g.lethalRemaining o already fromDeathtouch := by
  unfold lethalRemaining
  dsimp only
  split
  · omega
  · split
    · omega
    · exact Int.le_max_right _ 0

/-- Declarative CR 510.1a–d & 702.19b specification of a legal combat-damage
assignment for a single creature `asgn` in half `forAttackers` within `batch`. -/
def CombatAssignmentValid (g : Game) (asgn : CreatureCombatAssignment)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) : Prop :=
  ∃ src,
    g.findObject? asgn.source = some src ∧
    src.isOnBattlefield = true ∧
    0 ≤ asgn.toPlayer ∧
    (∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2) ∧
    (asgn.toCreatures.toList.map Prod.fst).Nodup ∧
    (∀ entry ∈ asgn.toCreatures, ∃ r ∈ g.legalCombatDamageRecipients src forAttackers, r.id = entry.1) ∧
    let recipients := g.legalCombatDamageRecipients src forAttackers
    let toCreatures := creatureDamageTotal asgn
    let dmg := g.combatDamageAmount src
    let liveDest := g.hasLiveAttackDestination src
    if forAttackers then
      src.status.attacking = true ∧
      let mayBypass := g.creatureMayAssignDamageAsUnblocked src
      if recipients.isEmpty then
        asgn.toCreatures.size = 0 ∧
        (if src.status.blocked && !g.hasTrample src && !mayBypass then
          asgn.toPlayer = 0
         else if !liveDest then
          asgn.toPlayer = 0
         else
          asgn.toPlayer = dmg ∨ (src.status.blocked = true ∧ mayBypass = true ∧ asgn.toPlayer = 0))
      else
        (if !liveDest then asgn.toPlayer = 0 ∧ toCreatures = dmg
         else toCreatures + asgn.toPlayer = dmg) ∧
        (0 < asgn.toPlayer →
          (mayBypass = true ∧ toCreatures = 0 ∧ asgn.toPlayer = dmg) ∨
          (g.hasTrample src = true ∧ ∀ b ∈ recipients, g.lethalRemaining b batch ≤ 0))
    else
      src.status.blocking.isEmpty = false ∧
      asgn.toPlayer = 0 ∧
      (if recipients.isEmpty then toCreatures = 0 else toCreatures = dmg)

theorem checkCombatAssignment_ok_iff (g : Game) (asgn : CreatureCombatAssignment)
    (forAttackers : Bool) (batch : Array CreatureCombatAssignment) :
    g.checkCombatAssignment asgn forAttackers batch = .ok () ↔
      CombatAssignmentValid g asgn forAttackers batch := by
  unfold checkCombatAssignment CombatAssignmentValid
  cases hf : g.findObject? asgn.source with
  | none =>
    simp [throw, throwThe, MonadExceptOf.throw]
  | some src =>
    simp only [bind, Except.bind, Option.some.injEq, exists_eq_left']
    by_cases hbf : src.isOnBattlefield = true
    · simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hneg : (decide (asgn.toPlayer < 0) || asgn.toCreatures.any (fun x => decide (x.2 < 0))) = true
      · simp only [hneg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff]
        rintro ⟨hp0, hcr0, _⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq, Array.any_eq_true] at hneg
        rcases hneg with hlt | ⟨i, hi, hlt⟩
        · omega
        · have := hcr0 asgn.toCreatures[i] (Array.getElem_mem hi); omega
      · have hnonneg : 0 ≤ asgn.toPlayer ∧ ∀ entry ∈ asgn.toCreatures, 0 ≤ entry.2 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Array.any_eq_true, not_or, not_exists] at hneg
          refine ⟨by omega, fun entry hentry => ?_⟩
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hentry
          have := hneg.2 i hi; omega
        simp only [hneg, Bool.false_eq_true, ↓reduceIte, hnonneg.1, eq_true hnonneg.2, true_and]
        by_cases hnd : combatNoDupRecipientsList (asgn.toCreatures.toList.map Prod.fst) = true
        · have hndL := (combatNoDupRecipientsList_iff_nodup _).mp hnd
          simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hndL, true_and]
          by_cases hrec : asgn.toCreatures.all (fun x => (g.legalCombatDamageRecipients src forAttackers).any (fun r => r.id == x.1)) = true
          · have hrecP : ∀ entry ∈ asgn.toCreatures,
                ∃ r ∈ g.legalCombatDamageRecipients src forAttackers, r.id = entry.1 := by
              intro entry hentry
              have ha := (Array.all_eq_true_iff_forall_mem.mp hrec) entry hentry
              obtain ⟨i, hi, hid⟩ := Array.any_eq_true.mp ha
              exact ⟨(g.legalCombatDamageRecipients src forAttackers)[i], Array.getElem_mem hi, eq_of_beq hid⟩
            simp only [hrec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eq_true hrecP, true_and]
            cases forAttackers with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hblk : src.status.blocking.isEmpty = true
              · simp [hblk, throw, throwThe, MonadExceptOf.throw]
              · have hblkF : src.status.blocking.isEmpty = false := by
                  cases hb : src.status.blocking.isEmpty <;> simp_all
                simp only [hblkF, Bool.false_eq_true, ↓reduceIte, true_and]
                by_cases htp : asgn.toPlayer = 0
                · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                  by_cases hemp : (g.legalCombatDamageRecipients src false).isEmpty = true
                  · simp only [hemp, ↓reduceIte]
                    by_cases hcr : creatureDamageTotal asgn = 0
                    · simp [hcr, pure, Except.pure]
                    · have hbne : (creatureDamageTotal asgn != 0) = true := bne_iff_ne.mpr hcr
                      simp [hbne, hcr, throw, throwThe, MonadExceptOf.throw]
                  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                    by_cases hcr : creatureDamageTotal asgn = g.combatDamageAmount src
                    · simp [hcr, pure, Except.pure]
                    · have hbne : (creatureDamageTotal asgn != g.combatDamageAmount src) = true := bne_iff_ne.mpr hcr
                      simp [hbne, hcr, throw, throwThe, MonadExceptOf.throw]
                · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                  simp [hbne, htp, throw, throwThe, MonadExceptOf.throw]
            | true =>
              simp only [↓reduceIte]
              by_cases hatk : src.status.attacking = true
              · simp only [hatk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                by_cases hemp : (g.legalCombatDamageRecipients src true).isEmpty = true
                · simp only [hemp, ↓reduceIte]
                  by_cases hsz : asgn.toCreatures.size = 0
                  · simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                    by_cases hblkNo : (src.status.blocked && !g.hasTrample src && !g.creatureMayAssignDamageAsUnblocked src) = true
                    · simp only [hblkNo, ↓reduceIte]
                      by_cases htp : asgn.toPlayer = 0
                      · simp [htp, pure, Except.pure]
                      · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                        simp [hbne, htp, throw, throwThe, MonadExceptOf.throw]
                    · simp only [hblkNo, Bool.false_eq_true, ↓reduceIte]
                      by_cases hlive : g.hasLiveAttackDestination src = true
                      · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        by_cases hcond : (asgn.toPlayer != g.combatDamageAmount src &&
                            !(src.status.blocked && g.creatureMayAssignDamageAsUnblocked src && asgn.toPlayer == 0)) = true
                        · simp only [hcond, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff]
                          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff] at hcond
                          rintro (heq | ⟨h1, h2, h3⟩)
                          · exact hcond.1 heq
                          · rcases hcond.2 with (h | h) | h <;> simp_all
                        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, true_iff]
                          by_cases heq : asgn.toPlayer = g.combatDamageAmount src
                          · exact Or.inl heq
                          · right
                            have hbne : (asgn.toPlayer != g.combatDamageAmount src) = true := bne_iff_ne.mpr heq
                            simp only [hbne, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff] at hcond
                            cases hb1 : src.status.blocked <;> cases hb2 : g.creatureMayAssignDamageAsUnblocked src <;>
                              cases hb3 : (asgn.toPlayer == 0) <;> simp_all
                      · have hliveF : g.hasLiveAttackDestination src = false := by
                          cases h : g.hasLiveAttackDestination src <;> simp_all
                        simp only [hliveF, Bool.not_false, ↓reduceIte]
                        by_cases htp : asgn.toPlayer = 0
                        · simp [htp, pure, Except.pure]
                        · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                          simp only [hbne, ↓reduceIte, htp, iff_false]
                          cases g.stillInGame (g.defendingPlayerOf src) <;>
                            simp [throw, throwThe, MonadExceptOf.throw]
                  · have hbne : (asgn.toCreatures.size != 0) = true := bne_iff_ne.mpr hsz
                    simp [hbne, hsz, throw, throwThe, MonadExceptOf.throw]
                · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                  by_cases hlive : g.hasLiveAttackDestination src = true
                  · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    by_cases hsum : creatureDamageTotal asgn + asgn.toPlayer = g.combatDamageAmount src
                    · simp only [hsum, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                      by_cases hpos : 0 < asgn.toPlayer
                      · have hgt : asgn.toPlayer > 0 := hpos
                        simp only [hgt, ↓reduceIte, true_implies]
                        by_cases hbyp : (g.creatureMayAssignDamageAsUnblocked src && creatureDamageTotal asgn == 0 &&
                            asgn.toPlayer == g.combatDamageAmount src) = true
                        · simp only [hbyp, ↓reduceIte, pure, Except.pure, true_iff]
                          simp only [Bool.and_eq_true, beq_iff_eq] at hbyp
                          exact Or.inl ⟨hbyp.1.1, hbyp.1.2, hbyp.2⟩
                        · simp only [hbyp, Bool.false_eq_true, ↓reduceIte]
                          have hnotByp : ¬(g.creatureMayAssignDamageAsUnblocked src = true ∧
                              creatureDamageTotal asgn = 0 ∧ asgn.toPlayer = g.combatDamageAmount src) := by
                            rintro ⟨h1, h2, h3⟩
                            exact hbyp (by simp [h1, h2, h3])
                          by_cases htr : g.hasTrample src = true
                          · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                            by_cases hany : (g.legalCombatDamageRecipients src true).any (fun b => decide (g.lethalRemaining b batch > 0)) = true
                            · simp only [hany, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff]
                              rintro (hb | hall)
                              · exact hnotByp hb
                              · obtain ⟨i, hi, hlt⟩ := Array.any_eq_true.mp hany
                                have hle := hall _ (Array.getElem_mem hi)
                                simp only [decide_eq_true_eq] at hlt
                                omega
                            · simp only [hany, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, true_iff]
                              right
                              intro b hb
                              obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
                              have hn : ¬(decide (g.lethalRemaining (g.legalCombatDamageRecipients src true)[i] batch > 0) = true) := by
                                intro ht
                                exact hany (Array.any_eq_true.mpr ⟨i, hi, ht⟩)
                              simp only [decide_eq_true_eq] at hn
                              omega
                          · have htrF : g.hasTrample src = false := by cases h : g.hasTrample src <;> simp_all
                            simp only [htrF, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                              except_error_eq_ok_iff, Bool.false_eq_true, false_and, or_false]
                            exact hnotByp
                      · have hngt : ¬(asgn.toPlayer > 0) := hpos
                        simp only [hngt, ↓reduceIte, pure, Except.pure, false_implies]
                    · have hbne : (creatureDamageTotal asgn + asgn.toPlayer != g.combatDamageAmount src) = true := bne_iff_ne.mpr hsum
                      simp [hbne, hsum, throw, throwThe, MonadExceptOf.throw]
                  · have hliveF : g.hasLiveAttackDestination src = false := by
                      cases h : g.hasLiveAttackDestination src <;> simp_all
                    simp only [hliveF, Bool.not_false, ↓reduceIte]
                    by_cases htp : asgn.toPlayer = 0
                    · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                      by_cases hcr : creatureDamageTotal asgn = g.combatDamageAmount src
                      · simp only [hcr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                        have hngt : ¬((0 : Int) > 0) := by omega
                        simp only [hngt, ↓reduceIte, pure, Except.pure, false_implies]
                      · have hbne : (creatureDamageTotal asgn != g.combatDamageAmount src) = true := bne_iff_ne.mpr hcr
                        simp [hbne, hcr, throw, throwThe, MonadExceptOf.throw]
                    · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                      simp only [hbne, ↓reduceIte, htp, false_and, iff_false]
                      cases g.stillInGame (g.defendingPlayerOf src) <;>
                        simp [throw, throwThe, MonadExceptOf.throw]
              · simp [hatk, throw, throwThe, MonadExceptOf.throw]
          · simp only [hrec, Bool.not_false, ↓reduceIte]
            constructor
            · intro h
              cases forAttackers <;>
                simp only [↓reduceIte, Bool.false_eq_true, throw, throwThe, MonadExceptOf.throw] at h <;>
                cases h
            · intro ⟨hrecP, _⟩
              exfalso
              apply hrec
              apply Array.all_eq_true_iff_forall_mem.mpr
              intro entry hentry
              obtain ⟨r, hr, hrid⟩ := hrecP entry hentry
              obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
              exact Array.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr hrid⟩
        · simp only [hnd, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            except_error_eq_ok_iff]
          intro ⟨hndL, _⟩
          exact hnd ((combatNoDupRecipientsList_iff_nodup _).mpr hndL)
    · simp [hbf, throw, throwThe, MonadExceptOf.throw]

/-! #### `defaultCombatAssignment` Soundness Helpers -/

private theorem creatureDamageTotal_push (xs : Array (ObjectId × Int)) (id : ObjectId) (n : Int) :
    (xs.push (id, n)).foldl (fun acc (_, m) => acc + m) 0 =
      xs.foldl (fun acc (_, m) => acc + m) 0 + n := by
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Array.foldl_toList]

private theorem creatureDamageTotal_set_add {xs : Array (ObjectId × Int)}
    (h0 : 0 < xs.size) (delta : Int) :
    (xs.set 0 ((xs[0]'h0).1, (xs[0]'h0).2 + delta) h0).foldl (fun acc (_, m) => acc + m) 0 =
      xs.foldl (fun acc (_, m) => acc + m) 0 + delta := by
  have hshift : ∀ (ls : List (ObjectId × Int)) (a b : Int),
      ls.foldl (fun acc (_, m) => acc + m) (a + b) =
        ls.foldl (fun acc (_, m) => acc + m) a + b := by
    intro ls
    induction ls with
    | nil => intro a b; rfl
    | cons x rest ih =>
      intro a b
      simp only [List.foldl_cons]
      have heq : a + b + x.2 = (a + x.2) + b := by omega
      rw [heq, ih]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_set]
  cases hxs : xs.toList with
  | nil =>
    have : xs.size = 0 := by rw [← Array.length_toList, hxs]; rfl
    omega
  | cons hd tl =>
    have hhd : xs[0]'h0 = hd := by
      rw [← Array.getElem_toList h0]; simp [hxs]
    simp only [List.set_cons_zero, List.foldl_cons, hhd]
    have heq : 0 + (hd.2 + delta) = (0 + hd.2) + delta := by omega
    rw [heq, hshift]

private theorem damageAssignedTo_append (as1 as2 : Array CreatureCombatAssignment) (id : ObjectId) :
    damageAssignedTo (as1 ++ as2) id = damageAssignedTo as1 id + damageAssignedTo as2 id := by
  have hshift : ∀ (ls : List CreatureCombatAssignment) (init : Int),
      ls.foldl (fun acc a => acc + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0) init =
        init + ls.foldl (fun acc a => acc + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0) 0 := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + _), ih (0 + _)]
      omega
  unfold damageAssignedTo
  rw [← Array.foldl_toList (xs := as1 ++ as2), Array.toList_append, List.foldl_append,
    hshift as2.toList, Array.foldl_toList, Array.foldl_toList]

private theorem damageAssignedTo_push (as : Array CreatureCombatAssignment)
    (a : CreatureCombatAssignment) (id : ObjectId) :
    damageAssignedTo (as.push a) id =
      damageAssignedTo as id +
        a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0 := by
  unfold damageAssignedTo
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Array.foldl_toList]

private theorem damageAssignedTo_nonneg {as : Array CreatureCombatAssignment}
    (hnn : ∀ a ∈ as, ∀ p ∈ a.toCreatures, 0 ≤ p.2) (id : ObjectId) :
    0 ≤ damageAssignedTo as id := by
  unfold damageAssignedTo
  rw [← Array.foldl_toList]
  have hinner : ∀ (ps : List (ObjectId × Int)) (init : Int),
      0 ≤ init → (∀ p ∈ ps, 0 ≤ p.2) →
      0 ≤ ps.foldl (fun n x => if x.1 == id then n + x.2 else n) init := by
    intro ps
    induction ps with
    | nil => intro init h _; exact h
    | cons p rest ih =>
      intro init hinit hall
      simp only [List.foldl_cons]
      apply ih
      · split
        · have := hall p List.mem_cons_self; omega
        · exact hinit
      · intro q hq; exact hall q (List.mem_cons_of_mem p hq)
  have houter : ∀ (ls : List CreatureCombatAssignment) (init : Int),
      0 ≤ init → (∀ a ∈ ls, ∀ p ∈ a.toCreatures, 0 ≤ p.2) →
      0 ≤ ls.foldl (fun acc a => acc + a.toCreatures.foldl (fun n x => if x.1 == id then n + x.2 else n) 0) init := by
    intro ls
    induction ls with
    | nil => intro init h _; exact h
    | cons a rest ih =>
      intro init hinit hall
      simp only [List.foldl_cons]
      apply ih
      · have hi : 0 ≤ a.toCreatures.foldl (fun n x => if x.1 == id then n + x.2 else n) 0 := by
          rw [← Array.foldl_toList]
          exact hinner a.toCreatures.toList 0 (by omega)
            (fun p hp => hall a List.mem_cons_self p (Array.mem_toList_iff.mp hp))
        omega
      · intro b hb; exact hall b (List.mem_cons_of_mem a hb)
  exact houter as.toList 0 (by omega) (fun a ha => hnn a (Array.mem_toList_iff.mp ha))

private theorem damageAssignedTo_le_of_prefix {as1 as2 : Array CreatureCombatAssignment}
    (hnn : ∀ a ∈ as2, ∀ p ∈ a.toCreatures, 0 ≤ p.2) (id : ObjectId) :
    damageAssignedTo as1 id ≤ damageAssignedTo (as1 ++ as2) id := by
  rw [damageAssignedTo_append]
  have h2 := damageAssignedTo_nonneg hnn id
  omega

private theorem damageAssignedTo_single_self (srcId id : ObjectId) (amt : Int) :
    damageAssignedTo #[{ source := srcId, toCreatures := #[(id, amt)] }] id = amt := by
  unfold damageAssignedTo
  simp

private theorem trample_fold_props (g : Game) (src : GameObject)
    (hfind : g.findObject? src.id = some src)
    (blockers : List GameObject) (initRem : Int) (initTc : Array (ObjectId × Int))
    (initAlr : Array CreatureCombatAssignment)
    (hrem : 0 ≤ initRem)
    (hnnTc : ∀ p ∈ initTc, 0 ≤ p.2)
    (hnnAlr : ∀ a ∈ initAlr, ∀ p ∈ a.toCreatures, 0 ≤ p.2) :
    let res := blockers.foldl (trampleAssignStep g src.id (g.hasDeathtouch src)) (initRem, initTc, initAlr)
    0 ≤ res.1 ∧
    res.1 ≤ initRem ∧
    res.2.1.foldl (fun acc (_, n) => acc + n) 0 + res.1 =
      initTc.foldl (fun acc (_, n) => acc + n) 0 + initRem ∧
    (∀ p ∈ res.2.1, 0 ≤ p.2) ∧
    (res.2.1.toList.map Prod.fst = initTc.toList.map Prod.fst ++ blockers.map (·.id)) ∧
    (∀ a ∈ res.2.2, ∀ p ∈ a.toCreatures, 0 ≤ p.2) ∧
    (∃ extra : Array CreatureCombatAssignment,
      res.2.2 = initAlr ++ extra ∧
      (∀ a ∈ extra, ∀ p ∈ a.toCreatures, 0 ≤ p.2) ∧
      ∀ id,
        damageAssignedTo extra id =
          res.2.1.foldl (fun n x => if x.1 == id then n + x.2 else n) 0 -
            initTc.foldl (fun n x => if x.1 == id then n + x.2 else n) 0) ∧
    (0 < res.1 →
      ∀ b ∈ blockers,
        let need0 := g.toughness b - b.status.damage
        need0 ≤ damageAssignedTo res.2.2 b.id ∨
        (∃ a ∈ initAlr, a.toCreatures.any (fun (tid, amt) => tid == b.id && amt > 0) &&
          (match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false)) ∨
        (g.hasDeathtouch src = true ∧
          ∃ amt > 0, (b.id, amt) ∈ res.2.1)) := by
  induction blockers generalizing initRem initTc initAlr with
  | nil =>
    refine ⟨hrem, Int.le_refl _, rfl, hnnTc, by simp, hnnAlr,
      ⟨#[], by simp, by intro _ h; simp at h, fun _ => by simp [damageAssignedTo]⟩,
      fun _ _ hb => by cases hb⟩
  | cons b rest ih =>
    simp only [List.foldl_cons, trampleAssignStep]
    let need := g.lethalRemaining b initAlr (fromDeathtouch := g.hasDeathtouch src)
    have hneed : 0 ≤ need := lethalRemaining_nonneg g b initAlr (g.hasDeathtouch src)
    let amt := min initRem need
    have hamt_nn : 0 ≤ amt := by dsimp only [amt]; omega
    have hamt_le : amt ≤ initRem := Int.min_le_left _ _
    have hrem1 : 0 ≤ initRem - amt := by omega
    have hnnTc1 : ∀ p ∈ initTc.push (b.id, amt), 0 ≤ p.2 := by
      intro p hp
      rcases Array.mem_push.mp hp with hold | rfl
      · exact hnnTc p hold
      · exact hamt_nn
    have hnnAlr1 : ∀ a ∈ initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] },
        ∀ p ∈ a.toCreatures, 0 ≤ p.2 := by
      intro a ha p hp
      rcases Array.mem_push.mp ha with hold | rfl
      · exact hnnAlr a hold p hp
      · simp only [Array.mem_singleton] at hp; subst hp; exact hamt_nn
    have ⟨hr1, hr2, hr3, hr4, hr5, hr6, ⟨extra, hexEq, hexNn, hexSum⟩, hr8⟩ :=
      ih (initRem - amt) (initTc.push (b.id, amt))
        (initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] })
        hrem1 hnnTc1 hnnAlr1
    have hsum1 : (initTc.push (b.id, amt)).foldl (fun acc (_, n) => acc + n) 0 + (initRem - amt) =
        initTc.foldl (fun acc (_, n) => acc + n) 0 + initRem := by
      rw [creatureDamageTotal_push]; omega
    have hpushEq : initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] } ++ extra =
        initAlr ++ (#[{ source := src.id, toCreatures := #[(b.id, amt)] }] ++ extra) := by
      apply Array.toList_inj.mp; simp
    refine ⟨hr1, Int.le_trans hr2 (by omega), hr3.trans hsum1, hr4, ?_, hr6, ?_, ?_⟩
    · rw [hr5, Array.toList_push, List.map_append]
      simp [List.append_assoc]
    · refine ⟨#[{ source := src.id, toCreatures := #[(b.id, amt)] }] ++ extra, ?_, ?_, ?_⟩
      · rw [hexEq, hpushEq]
      · intro a ha p hp
        rcases Array.mem_append.mp ha with h1 | h2
        · simp only [Array.mem_singleton] at h1; subst h1
          simp only [Array.mem_singleton] at hp; subst hp; exact hamt_nn
        · exact hexNn a h2 p hp
      · intro id
        rw [damageAssignedTo_append, hexSum id]
        have hstepTc :
            (initTc.push (b.id, amt)).foldl (fun n x => if x.1 == id then n + x.2 else n) 0 =
              initTc.foldl (fun n x => if x.1 == id then n + x.2 else n) 0 +
                if b.id == id then amt else 0 := by
          rw [← Array.foldl_toList, Array.toList_push, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, Array.foldl_toList]
          split <;> omega
        have hsing : damageAssignedTo #[{ source := src.id, toCreatures := #[(b.id, amt)] }] id =
            if b.id == id then amt else 0 := by
          unfold damageAssignedTo
          simp
        rw [hsing, hstepTc]
        dsimp only [amt, need]
        omega
    · intro hpos b' hb'
      rcases List.mem_cons.mp hb' with hbb | hrest
      · subst b'
        -- First blocker `b`: since `0 < res.1 ≤ initRem - amt`, we had `need ≤ initRem`, so `amt = need`.
        have hamt_eq : amt = need := by
          have : amt < initRem := by dsimp only [amt, need] at hr2 ⊢; omega
          dsimp only [amt] at this ⊢
          omega
        have hle_dmg : damageAssignedTo (initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] }) b.id ≤
            damageAssignedTo (rest.foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
              (initRem - amt, initTc.push (b.id, amt), initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] })).2.2 b.id := by
          rw [hexEq]
          exact damageAssignedTo_le_of_prefix hexNn b.id
        have hneedDef : need =
            let rem := max (g.toughness b - b.status.damage - damageAssignedTo initAlr b.id) 0
            let alrDt := initAlr.any (fun a =>
              a.toCreatures.any (fun (tid, m) => tid == b.id && m > 0) &&
                match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false)
            if rem == 0 || alrDt then 0
            else if g.hasDeathtouch src then 1
            else rem := rfl
        dsimp only at hneedDef
        by_cases hrem0 : max (g.toughness b - b.status.damage - damageAssignedTo initAlr b.id) 0 = 0
        · left
          have h1 : damageAssignedTo initAlr b.id ≤
              damageAssignedTo (initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] }) b.id := by
            have hsing : #[(b.id, amt)].foldl (fun n (tid, m) => if tid == b.id then n + m else n) 0 = amt := by
              simp
            rw [damageAssignedTo_push, hsing]
            omega
          dsimp only [amt, need] at hle_dmg h1
          omega
        · by_cases halrDt : initAlr.any (fun a =>
              a.toCreatures.any (fun (tid, m) => tid == b.id && m > 0) &&
                match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false) = true
          · right; left
            obtain ⟨i, hi, hpred⟩ := Array.any_eq_true.mp halrDt
            exact ⟨initAlr[i], Array.getElem_mem hi, hpred⟩
          · have hcondF : ((max (g.toughness b - b.status.damage - damageAssignedTo initAlr b.id) 0 == 0) ||
                initAlr.any (fun a =>
                  a.toCreatures.any (fun (tid, m) => tid == b.id && m > 0) &&
                    match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false)) = false := by
              simp [hrem0, halrDt]
            rw [hcondF] at hneedDef
            simp only [Bool.false_eq_true, ↓reduceIte] at hneedDef
            by_cases hdt : g.hasDeathtouch src = true
            · rw [hdt] at hneedDef
              simp only [↓reduceIte] at hneedDef
              right; right
              refine ⟨hdt, 1, by omega, ?_⟩
              have hmem1 : (b.id, (1 : Int)) ∈ initTc.push (b.id, amt) := by
                rw [hamt_eq, hneedDef]; exact Array.mem_push.mpr (Or.inr rfl)
              have hsub : ∀ (ls : List GameObject) (st : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment)
                  (p : ObjectId × Int), p ∈ st.2.1 →
                  p ∈ (ls.foldl (trampleAssignStep g src.id (g.hasDeathtouch src)) st).2.1 := by
                intro ls
                induction ls with
                | nil => intro st p hp; exact hp
                | cons c cs ihc =>
                  intro st p hp
                  simp only [List.foldl_cons, trampleAssignStep]
                  exact ihc _ p (Array.mem_push.mpr (Or.inl hp))
              exact hsub rest _ _ hmem1
            · have hdtF : g.hasDeathtouch src = false := by cases h : g.hasDeathtouch src <;> simp_all
              rw [hdtF] at hneedDef
              simp only [Bool.false_eq_true, ↓reduceIte] at hneedDef
              left
              have hstep : damageAssignedTo (initAlr.push { source := src.id, toCreatures := #[(b.id, amt)] }) b.id =
                  damageAssignedTo initAlr b.id + amt := by
                rw [damageAssignedTo_push]
                simp
              dsimp only [amt, need] at hle_dmg hstep hamt_eq hneedDef
              omega
      · rcases hr8 hpos b' hrest with h1 | ⟨a, ha, hpred⟩ | h3
        · exact Or.inl h1
        · rcases Array.mem_push.mp ha with hold | rfl
          · exact Or.inr (Or.inl ⟨a, hold, hpred⟩)
          · simp only [Bool.and_eq_true, hfind] at hpred
            obtain ⟨hcr, hdt⟩ := hpred
            obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp hcr
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [Array.getElem_singleton, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
            obtain ⟨hbid, hamtPos⟩ := hp
            right; right
            refine ⟨hdt, amt, hamtPos, ?_⟩
            have hmem1 : (b'.id, amt) ∈ initTc.push (b.id, amt) := by
              rw [← hbid]; exact Array.mem_push.mpr (Or.inr rfl)
            have hsub : ∀ (ls : List GameObject) (st : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment)
                (p : ObjectId × Int), p ∈ st.2.1 →
                p ∈ (ls.foldl (trampleAssignStep g src.id (g.hasDeathtouch src)) st).2.1 := by
              intro ls
              induction ls with
              | nil => intro st p hp; exact hp
              | cons c cs ihc =>
                intro st p hp
                simp only [List.foldl_cons, trampleAssignStep]
                exact ihc _ p (Array.mem_push.mpr (Or.inl hp))
            exact hsub rest _ _ hmem1
        · exact Or.inr (Or.inr h3)

/-- `defaultCombatAssignment` produces a CR 510.1a–d / 702.19b-legal assignment
for every valid attacking or blocking creature on the battlefield when evaluated
in any non-negative `batch` containing `already` and the resulting assignment. -/
theorem defaultCombatAssignment_ok (g : Game) (src : GameObject) (forAttackers : Bool)
    (already : Array CreatureCombatAssignment)
    (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hrole : if forAttackers then src.status.attacking = true
             else src.status.blocking.isEmpty = false)
    (hnodupBlockers : forAttackers = true → ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (hbatch : ∃ tail : Array CreatureCombatAssignment,
      batch = already ++ #[g.defaultCombatAssignment src forAttackers already] ++ tail ∧
      (∀ a ∈ already, ∀ p ∈ a.toCreatures, 0 ≤ p.2) ∧
      (∀ a ∈ tail, ∀ p ∈ a.toCreatures, 0 ≤ p.2)) :
    g.checkCombatAssignment (g.defaultCombatAssignment src forAttackers already) forAttackers batch = .ok () := by
  rw [checkCombatAssignment_ok_iff]
  let asgn := g.defaultCombatAssignment src forAttackers already
  have hdmg_nn : 0 ≤ g.combatDamageAmount src := combatDamageAmount_nonneg g src
  cases forAttackers with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrole
    unfold CombatAssignmentValid
    dsimp only [asgn, defaultCombatAssignment, legalCombatDamageRecipients]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hpos
      have hne : (g.creaturesBlockedBy src).isEmpty = false := by
        unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
      refine ⟨src, hfind, hbf, Int.le_refl 0, ?_, ?_, ?_, hrole, rfl, ?_⟩
      · intro entry hentry; simp only [Array.mem_singleton] at hentry; subst hentry; exact hdmg_nn
      · simp
      · intro entry hentry
        simp only [Array.mem_singleton] at hentry; subst hentry
        exact ⟨(g.creaturesBlockedBy src)[0]'hpos, Array.getElem_mem hpos, rfl⟩
      · simp [hne, creatureDamageTotal]
    · rename_i hzero
      have hemp : (g.creaturesBlockedBy src).isEmpty = true := by
        unfold Array.isEmpty; simp only [decide_eq_true_eq]; omega
      refine ⟨src, hfind, hbf, Int.le_refl 0, by intro _ h; simp at h, by simp,
        by intro _ h; simp at h, hrole, rfl, ?_⟩
      simp [hemp, creatureDamageTotal]
  | true =>
    simp only [↓reduceIte] at hrole
    have hndBlk := hnodupBlockers rfl
    unfold CombatAssignmentValid
    refine ⟨src, ?_⟩
    dsimp only [asgn, defaultCombatAssignment, legalCombatDamageRecipients]
    simp only [↓reduceIte]
    split
    · rename_i hpos
      have hne : (g.blockersOf src.id).isEmpty = false := by
        unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases htr : g.hasTrample src = true
      · simp only [htr, ↓reduceIte]
        obtain ⟨tail, hbatchEq, hnnAlr, hnnTail⟩ := hbatch
        have hfold := trample_fold_props g src hfind (g.blockersOf src.id).toList
          (g.combatDamageAmount src) #[] already hdmg_nn (by intro _ h; simp at h) hnnAlr
        rw [Array.foldl_toList] at hfold
        obtain ⟨hremNn, _, hsumEq, hnnTc, hmapFst, _, ⟨extra, hexEq, hexNn, hexSum⟩, hlethal⟩ := hfold
        let res := (g.blockersOf src.id).foldl
          (trampleAssignStep g src.id (g.hasDeathtouch src)) (g.combatDamageAmount src, #[], already)
        have hremNn' : 0 ≤ res.1 := hremNn
        have hmapId : res.2.1.toList.map Prod.fst = (g.blockersOf src.id).toList.map (·.id) := by
          simpa using hmapFst
        have hrecMem : ∀ entry ∈ res.2.1, ∃ r ∈ g.blockersOf src.id, r.id = entry.1 := by
          intro entry hentry
          have h1 : entry.1 ∈ res.2.1.toList.map Prod.fst :=
            List.mem_map.mpr ⟨entry, Array.mem_toList_iff.mpr hentry, rfl⟩
          rw [hmapId] at h1
          obtain ⟨r, hr, hrid⟩ := List.mem_map.mp h1
          exact ⟨r, Array.mem_toList_iff.mp hr, hrid⟩
        by_cases hlive : g.hasLiveAttackDestination src = true
        · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hfind, hbf, hremNn', hnnTc, hmapId ▸ hndBlk, hrecMem, hrole, ?_, ?_⟩
          · simpa [creatureDamageTotal] using hsumEq
          · intro hremPos
            right
            refine ⟨trivial, fun b hb => ?_⟩
            have hbL : b ∈ (g.blockersOf src.id).toList := Array.mem_toList_iff.mpr hb
            have hbatch_asgn : g.defaultCombatAssignment src true already =
                { source := src.id, toCreatures := res.2.1, toPlayer := res.1 } := by
              simp [defaultCombatAssignment, hpos, htr, hlive, res]
            have hdmgBatch : damageAssignedTo batch b.id =
                damageAssignedTo already b.id +
                  res.2.1.foldl (fun n x => if x.1 == b.id then n + x.2 else n) 0 +
                  damageAssignedTo tail b.id := by
              rw [hbatchEq, damageAssignedTo_append, damageAssignedTo_append, hbatch_asgn]
              simp [damageAssignedTo]
            have hres22_dmg : damageAssignedTo res.2.2 b.id =
                damageAssignedTo already b.id +
                  res.2.1.foldl (fun n x => if x.1 == b.id then n + x.2 else n) 0 := by
              dsimp only [res]
              rw [hexEq, damageAssignedTo_append, hexSum b.id]
              simp
            have htailNn : 0 ≤ damageAssignedTo tail b.id := damageAssignedTo_nonneg hnnTail b.id
            unfold lethalRemaining
            dsimp only
            rcases hlethal hremPos b hbL with hle | ⟨a, ha, hpred⟩ | ⟨hdt, amt, hamtPos, hmemTc⟩
            · have hzero : max (g.toughness b - b.status.damage - damageAssignedTo batch b.id) 0 = 0 := by
                dsimp only [res] at hdmgBatch hres22_dmg
                omega
              simp [hzero]
            · split
              · exact Int.le_refl 0
              · rename_i hneg
                exfalso; apply hneg
                rw [Bool.or_eq_true]; right
                have haB : a ∈ batch := by
                  rw [hbatchEq]
                  exact Array.mem_append.mpr (Or.inl (Array.mem_append.mpr (Or.inl ha)))
                obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp haB
                exact Array.any_eq_true.mpr ⟨i, hi, hpred⟩
            · split
              · exact Int.le_refl 0
              · rename_i hneg
                exfalso; apply hneg
                rw [Bool.or_eq_true]; right
                have haB : g.defaultCombatAssignment src true already ∈ batch := by
                  rw [hbatchEq]
                  exact Array.mem_append.mpr (Or.inl (Array.mem_append.mpr (Or.inr (Array.mem_singleton.mpr rfl))))
                obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp haB
                refine Array.any_eq_true.mpr ⟨i, hi, ?_⟩
                rw [hEq, hbatch_asgn]
                simp only [Bool.and_eq_true, hfind, hdt, and_true]
                obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hmemTc
                exact Array.any_eq_true.mpr ⟨j, hj, by rw [hjEq]; simp [hamtPos]⟩
        · have hliveF : g.hasLiveAttackDestination src = false := by
            cases h : g.hasLiveAttackDestination src <;> simp_all
          simp only [hliveF, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          have htc : 0 < res.2.1.size := by
            have := congrArg List.length hmapId
            simp only [List.length_map, Array.length_toList] at this
            omega
          let tc' := res.2.1.set 0 ((res.2.1[0]'htc).1, (res.2.1[0]'htc).2 + res.1) htc
          have hnnTc' : ∀ p ∈ tc', 0 ≤ p.2 := by
            intro p hp
            rcases Array.mem_or_eq_of_mem_set hp with hold | rfl
            · exact hnnTc p hold
            · have h0 := hnnTc (res.2.1[0]'htc) (Array.getElem_mem htc)
              dsimp only; omega
          have hmapId' : tc'.toList.map Prod.fst = res.2.1.toList.map Prod.fst := by
            dsimp only [tc']
            rw [Array.toList_set]
            cases hxs : res.2.1.toList with
            | nil =>
              have : res.2.1.size = 0 := by rw [← Array.length_toList, hxs]; rfl
              omega
            | cons hd tl =>
              have hhd : res.2.1[0]'htc = hd := by
                rw [← Array.getElem_toList htc]; simp [hxs]
              simp [hhd]
          have hrecMem' : ∀ entry ∈ tc', ∃ r ∈ g.blockersOf src.id, r.id = entry.1 := by
            intro entry hentry
            have h1 : entry.1 ∈ tc'.toList.map Prod.fst :=
              List.mem_map.mpr ⟨entry, Array.mem_toList_iff.mpr hentry, rfl⟩
            rw [hmapId', hmapId] at h1
            obtain ⟨r, hr, hrid⟩ := List.mem_map.mp h1
            exact ⟨r, Array.mem_toList_iff.mp hr, hrid⟩
          refine ⟨hfind, hbf, Int.le_refl 0, hnnTc', hmapId' ▸ hmapId ▸ hndBlk, hrecMem',
            hrole, ⟨trivial, ?_⟩, fun h => by omega⟩
          change tc'.foldl (fun acc (_, n) => acc + n) 0 = g.combatDamageAmount src
          dsimp only [tc']
          rw [creatureDamageTotal_set_add htc res.1]
          simpa using hsumEq
      · have htrF : g.hasTrample src = false := by cases h : g.hasTrample src <;> simp_all
        simp only [htrF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hfind, hbf, Int.le_refl 0, ?_, by simp, ?_, hrole, ?_, fun h => by omega⟩
        · intro entry hentry; simp only [Array.mem_singleton] at hentry; subst hentry; exact hdmg_nn
        · intro entry hentry
          simp only [Array.mem_singleton] at hentry; subst hentry
          exact ⟨(g.blockersOf src.id)[0]'hpos, Array.getElem_mem hpos, rfl⟩
        · split
          · exact ⟨trivial, by simp [creatureDamageTotal]⟩
          · simp [creatureDamageTotal]
    · rename_i hzero
      have hemp : (g.blockersOf src.id).isEmpty = true := by
        unfold Array.isEmpty; simp only [decide_eq_true_eq]; omega
      simp only [hemp, ↓reduceIte]
      by_cases hcond : ((src.status.blocked && !g.hasTrample src && !g.creatureMayAssignDamageAsUnblocked src) ||
          !g.hasLiveAttackDestination src) = true
      · simp only [hcond, ↓reduceIte]
        refine ⟨hfind, hbf, Int.le_refl 0, by intro _ h; simp at h, by simp,
          by intro _ h; simp at h, hrole, rfl, ?_⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with h1 | h2
        · simp [h1]
        · split
          · trivial
          · simp [h2]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
        have hblkF : (src.status.blocked && !g.hasTrample src && !g.creatureMayAssignDamageAsUnblocked src) = false := by
          cases h : (src.status.blocked && !g.hasTrample src && !g.creatureMayAssignDamageAsUnblocked src) <;> simp_all
        have hliveT : g.hasLiveAttackDestination src = true := by
          cases h : g.hasLiveAttackDestination src <;> simp_all
        simp only [hliveT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hblkF]
        refine ⟨hfind, hbf, hdmg_nn, by intro _ h; simp at h, by simp,
          by intro _ h; simp at h, hrole, rfl, Or.inl trivial⟩

end Game
end Mtg.Engine
