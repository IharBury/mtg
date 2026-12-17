import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.StateBasedActions

/-!
# SBA Legend-Rule & Player Decision Contracts (`Mtg.Engine.Proofs.RulesDecisions`)

Parallel non-precompiled Tier-B kernel-checked theorem suite covering:
- `Game.StateBasedActions`: `defaultLegendToKeep_mem`, `legendRuleGroups_size_ge_two`
- `Game.Decisions`: `uniqueObjectIdsList_iff_nodup`, `uniqueObjectIds_iff_nodup`,
  `isPermutation_iff_perm`, `isPermutation_iff_perm_of_nodup`,
  `checkLookedPiles_ok_iff`, `scryLookedIds_mem_hasObject`,
  `checkLookedPiles_top_hasObject`.
-/

namespace Mtg.Engine
namespace Game

private local instance instLawfulBEqObjectIdRD : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdRD : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private theorem except_error_eq_ok_iff_rd {ε α : Type} {e : ε} {a : α} {P : Prop} :
    ((Except.error e : Except ε α) = Except.ok a ↔ P) ↔ ¬P :=
  Iff.intro (fun h hp => nomatch h.mpr hp)
    (fun hnp => Iff.intro (fun h => nomatch h) (fun hp => absurd hp hnp))

private theorem mem_of_mem_extract_rd {α : Type} {xs : Array α} {start stop : Nat} {x : α}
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
      ∀ entry ∈ g.legendGroupsForPlayer p legs, 2 ≤ entry.2.2.size := by
    intro p legs
    unfold legendGroupsForPlayer
    rw [← Array.foldl_toList]
    let innerStep : (Array String × Array (PlayerId × String × Array ObjectId)) → String →
        (Array String × Array (PlayerId × String × Array ObjectId)) :=
      fun (seen, out) nm =>
        if nm.isEmpty || seen.contains nm then (seen, out)
        else
          let rawGroup := legs.filter (fun x => g.hasName x nm)
          if rawGroup.size < 2 then (seen.push nm, out)
          else
            let group := rawGroup.filter (fun x => !g.legendRuleExemptForObject p x)
            let ids := group.map (·.id)
            let out' :=
              if group.size ≥ 2 && !out.any (fun e => e.2.2 == ids) then out.push (p, nm, ids)
              else out
            (seen.push nm, out')
    have hinner : ∀ (nms : List String)
        (init : Array String × Array (PlayerId × String × Array ObjectId)),
        (∀ entry ∈ init.2, 2 ≤ entry.2.2.size) →
        ∀ entry ∈ (nms.foldl innerStep init).2, 2 ≤ entry.2.2.size := by
      intro nms
      induction nms with
      | nil => intro init hinit; exact hinit
      | cons nm rest ih =>
        intro ⟨seen, out⟩ hinit
        simp only [List.foldl_cons]
        apply ih
        intro entry hentry
        dsimp only [innerStep] at hentry
        split at hentry
        · exact hinit entry hentry
        · split at hentry
          · exact hinit entry hentry
          · split at hentry
            · rename_i hcond
              rcases Array.mem_push.mp hentry with hold | rfl
              · exact hinit entry hold
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                simpa [Array.size_map] using hcond.1
            · exact hinit entry hentry
    let step : (Array String × Array (PlayerId × String × Array ObjectId)) → GameObject →
        (Array String × Array (PlayerId × String × Array ObjectId)) :=
      fun acc o => (g.effectiveNames o).foldl innerStep acc
    have hfold : ∀ (xs : List GameObject)
        (init : Array String × Array (PlayerId × String × Array ObjectId)),
        (∀ entry ∈ init.2, 2 ≤ entry.2.2.size) →
        ∀ entry ∈ (xs.foldl step init).2, 2 ≤ entry.2.2.size := by
      intro xs
      induction xs with
      | nil => intro init hinit; exact hinit
      | cons o rest ih =>
        intro init hinit
        simp only [List.foldl_cons]
        apply ih
        dsimp only [step]
        rw [← Array.foldl_toList]
        exact hinner (g.effectiveNames o).toList init hinit
    exact hfold legs.toList (#[], #[]) (by intro _ h; simp at h)
  unfold legendRuleGroups
  rw [← Array.foldl_toList]
  let legsOf (p : PlayerId) : Array GameObject :=
    (g.legendaryPermanentsOf p).filter (fun o =>
      match onlyIds with
      | some ids => ids.contains o.id
      | none => true)
  let outerStep : Array (PlayerId × String × Array ObjectId) → PlayerId →
      Array (PlayerId × String × Array ObjectId) :=
    fun out p =>
      let legs := legsOf p
      if legs.size < 2 then out
      else out ++ g.legendGroupsForPlayer p legs
  have houter : ∀ (ps : List PlayerId) (init : Array (PlayerId × String × Array ObjectId)),
      (∀ entry ∈ init, 2 ≤ entry.2.2.size) →
      ∀ entry ∈ ps.foldl outerStep init, 2 ≤ entry.2.2.size := by
    intro ps
    induction ps with
    | nil => intro init hinit; exact hinit
    | cons p rest ih =>
      intro init hinit
      simp only [List.foldl_cons]
      apply ih
      intro entry hentry
      dsimp only [outerStep] at hentry
      split at hentry
      · exact hinit entry hentry
      · rcases Array.mem_append.mp hentry with hold | hnew
        · exact hinit entry hold
        · exact hplayer p (legsOf p) entry hnew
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

theorem checkLookedPiles_ok_iff_for (g : Game) (p q libraryOwner : PlayerId) (count : Nat)
    (top rest : Array ObjectId) (verb rule : String) :
    g.checkLookedPiles p q count top rest verb rule libraryOwner = .ok () ↔
      p = q ∧ (top ++ rest).toList.Nodup ∧
      (top ++ rest).toList.Perm (g.scryLookedIds libraryOwner count).toList := by
  unfold checkLookedPiles
  by_cases hpq : p = q
  · subst hpq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, true_and]
    by_cases hnd : uniqueObjectIds (top ++ rest) = true
    · simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hperm : isPermutation (top ++ rest) (g.scryLookedIds libraryOwner count) = true
      · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact (isPermutation_iff_perm (top ++ rest) (g.scryLookedIds libraryOwner count)).mp hperm
      · simp only [hperm, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          except_error_eq_ok_iff_rd]
        intro ⟨hndL, hpL⟩
        exact hperm ((isPermutation_iff_perm _ _).mpr ⟨hndL, hpL⟩)
    · simp only [hnd, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        except_error_eq_ok_iff_rd]
      intro ⟨hndL, _⟩
      exact hnd ((uniqueObjectIds_iff_nodup _).mpr hndL)
  · have hbne : (p != q) = true := bne_iff_ne.mpr hpq
    simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      except_error_eq_ok_iff_rd]
    intro h
    exact hpq h.1

theorem checkLookedPiles_ok_iff (g : Game) (p q : PlayerId) (count : Nat)
    (top rest : Array ObjectId) (verb rule : String) :
    g.checkLookedPiles p q count top rest verb rule = .ok () ↔
      p = q ∧ (top ++ rest).toList.Nodup ∧
      (top ++ rest).toList.Perm (g.scryLookedIds p count).toList :=
  checkLookedPiles_ok_iff_for g p q p count top rest verb rule

theorem scryLookedIds_mem_hasObject {g : Game} (hinv : g.CoreInv) (p : PlayerId) (count : Nat)
    {id : ObjectId} (hid : id ∈ g.scryLookedIds p count) :
    g.HasObject id := by
  unfold scryLookedIds at hid
  dsimp only at hid
  have hmemLib : id ∈ (((g.findPlayer? p).map (·.library)).getD #[]) :=
    mem_of_mem_extract_rd hid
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

end Game
end Mtg.Engine
