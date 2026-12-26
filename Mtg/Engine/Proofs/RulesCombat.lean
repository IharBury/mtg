import Mtg.Engine.Game.Combat

/-!
# Combat & Combat-Assignment Contracts (`Mtg.Engine.Proofs.RulesCombat`)

Parallel non-precompiled Tier-B kernel-checked theorem suite covering CR 510.1a–d
and CR 702.19b combat-damage assignment:
- `combatNoDupRecipientsList_iff_nodup`, `combatDamageAmount_nonneg`,
  `lethalRemaining_nonneg`
- Declarative `CombatAssignmentValid` specification
- `checkCombatAssignment_ok_iff`, `defaultCombatAssignment_ok`.
-/

namespace Mtg.Engine
namespace Game

private local instance instLawfulBEqObjectIdRC : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private theorem except_error_eq_ok_iff_rc {ε α : Type} {e : ε} {a : α} {P : Prop} :
    ((Except.error e : Except ε α) = Except.ok a ↔ P) ↔ ¬P :=
  Iff.intro (fun h hp => nomatch h.mpr hp)
    (fun hnp => Iff.intro (fun h => nomatch h) (fun hp => absurd hp hnp))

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
  split
  · exact Int.le_refl 0
  · exact Int.le_max_right _ 0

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
    simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_and, exists_false]
  | some src =>
    simp only [bind, Except.bind, Option.some.injEq, exists_eq_left']
    by_cases hbf : src.isOnBattlefield = true
    · simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hneg : (decide (asgn.toPlayer < 0) || asgn.toCreatures.any (fun x => decide (x.2 < 0))) = true
      · simp only [hneg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff_rc]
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
              · simp only [hblk, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                  reduceCtorEq, Bool.true_eq_false, false_and]
              · have hblkF : src.status.blocking.isEmpty = false := Bool.eq_false_iff.mpr hblk
                simp only [hblkF, Bool.false_eq_true, ↓reduceIte, true_and]
                by_cases htp : asgn.toPlayer = 0
                · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                  by_cases hemp : (g.legalCombatDamageRecipients src false).isEmpty = true
                  · simp only [hemp, ↓reduceIte]
                    by_cases hcr : creatureDamageTotal asgn = 0
                    · simp only [hcr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                    · have hbne : (creatureDamageTotal asgn != 0) = true := bne_iff_ne.mpr hcr
                      simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                        except_error_eq_ok_iff_rc]
                      exact hcr
                  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                    by_cases hcr : creatureDamageTotal asgn = g.combatDamageAmount src
                    · simp only [hcr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                    · have hbne : (creatureDamageTotal asgn != g.combatDamageAmount src) = true := bne_iff_ne.mpr hcr
                      simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                        except_error_eq_ok_iff_rc]
                      exact hcr
                · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                  simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                    except_error_eq_ok_iff_rc]
                  exact fun h => htp h.1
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
                      · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                      · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                        simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                          except_error_eq_ok_iff_rc]
                        exact htp
                    · simp only [hblkNo, Bool.false_eq_true, ↓reduceIte]
                      by_cases hlive : g.hasLiveAttackDestination src = true
                      · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        by_cases hcond : (asgn.toPlayer != g.combatDamageAmount src &&
                            !(src.status.blocked && g.creatureMayAssignDamageAsUnblocked src && asgn.toPlayer == 0)) = true
                        · simp only [hcond, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff_rc]
                          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
                            beq_eq_false_iff_ne] at hcond
                          rintro (heq | ⟨h1, h2, h3⟩)
                          · exact hcond.1 heq
                          · rcases hcond.2 with (h | h) | h
                            · exact Bool.noConfusion (h1.symm.trans h)
                            · exact Bool.noConfusion (h2.symm.trans h)
                            · exact h h3
                        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, true_iff]
                          by_cases heq : asgn.toPlayer = g.combatDamageAmount src
                          · exact Or.inl heq
                          · right
                            have hbne : (asgn.toPlayer != g.combatDamageAmount src) = true := bne_iff_ne.mpr heq
                            have htri : (src.status.blocked && g.creatureMayAssignDamageAsUnblocked src &&
                                asgn.toPlayer == 0) = true := by
                              have hcF := Bool.eq_false_iff.mpr hcond
                              rw [hbne, Bool.true_and] at hcF
                              simpa only [Bool.not_eq_false'] using hcF
                            simp only [Bool.and_eq_true, beq_iff_eq] at htri
                            exact ⟨htri.1.1, htri.1.2, htri.2⟩
                      · have hliveF : g.hasLiveAttackDestination src = false := Bool.eq_false_iff.mpr hlive
                        simp only [hliveF, Bool.not_false, ↓reduceIte]
                        by_cases htp : asgn.toPlayer = 0
                        · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                        · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                          simp only [hbne, ↓reduceIte, htp, iff_false]
                          cases g.stillInGame (g.defendingPlayerOf src) <;>
                            simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
                              throw, throwThe, MonadExceptOf.throw, reduceCtorEq, not_false_eq_true]
                  · have hbne : (asgn.toCreatures.size != 0) = true := bne_iff_ne.mpr hsz
                    simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                      except_error_eq_ok_iff_rc]
                    exact fun h => hsz h.1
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
                            exact hbyp (by simp only [h1, h2, h3, beq_self_eq_true, Bool.and_self])
                          by_cases htr : g.hasTrample src = true
                          · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                            by_cases hany : (g.legalCombatDamageRecipients src true).any (fun b => decide (g.lethalRemaining b batch > 0)) = true
                            · simp only [hany, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_error_eq_ok_iff_rc]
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
                          · have htrF : g.hasTrample src = false := Bool.eq_false_iff.mpr htr
                            simp only [htrF, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                              except_error_eq_ok_iff_rc, Bool.false_eq_true, false_and, or_false]
                            exact hnotByp
                      · have hngt : ¬(asgn.toPlayer > 0) := hpos
                        simp only [hngt, ↓reduceIte, pure, Except.pure, false_implies]
                    · have hbne : (creatureDamageTotal asgn + asgn.toPlayer != g.combatDamageAmount src) = true := bne_iff_ne.mpr hsum
                      simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                        except_error_eq_ok_iff_rc]
                      exact fun h => hsum h.1
                  · have hliveF : g.hasLiveAttackDestination src = false := Bool.eq_false_iff.mpr hlive
                    simp only [hliveF, Bool.not_false, ↓reduceIte]
                    by_cases htp : asgn.toPlayer = 0
                    · simp only [htp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                      by_cases hcr : creatureDamageTotal asgn = g.combatDamageAmount src
                      · simp only [hcr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                        have hngt : ¬((0 : Int) > 0) := by omega
                        simp only [hngt, ↓reduceIte, pure, Except.pure, false_implies]
                      · have hbne : (creatureDamageTotal asgn != g.combatDamageAmount src) = true := bne_iff_ne.mpr hcr
                        simp only [hbne, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                          except_error_eq_ok_iff_rc]
                        exact fun h => hcr h.1
                    · have hbne : (asgn.toPlayer != 0) = true := bne_iff_ne.mpr htp
                      simp only [hbne, ↓reduceIte, htp, false_and, iff_false]
                      cases g.stillInGame (g.defendingPlayerOf src) <;>
                        simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
                          throw, throwThe, MonadExceptOf.throw, reduceCtorEq, not_false_eq_true]
              · have hatkF : src.status.attacking = false := Bool.eq_false_iff.mpr hatk
                simp only [hatkF, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                  reduceCtorEq, Bool.false_eq_true, false_and]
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
            except_error_eq_ok_iff_rc]
          intro ⟨hndL, _⟩
          exact hnd ((combatNoDupRecipientsList_iff_nodup _).mpr hndL)
    · have hbfF : src.isOnBattlefield = false := Bool.eq_false_iff.mpr hbf
      simp only [hbfF, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq, Bool.false_eq_true, false_and]

/-! #### `defaultCombatAssignment` Soundness Helpers -/

private theorem creatureDamageTotal_push (xs : Array (ObjectId × Int)) (id : ObjectId) (n : Int) :
    (xs.push (id, n)).foldl (fun acc (_, m) => acc + m) 0 =
      xs.foldl (fun acc (_, m) => acc + m) 0 + n := by
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Array.foldl_toList]

private theorem creatureDamageTotal_singleton (id : ObjectId) (n : Int) :
    (#[(id, n)] : Array (ObjectId × Int)).foldl (fun acc (_, m) => acc + m) 0 = n := by
  change 0 + n = n
  omega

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
      rw [← Array.getElem_toList h0]; simp only [hxs, List.getElem_cons_zero]
    simp only [List.set_cons_zero, List.foldl_cons, hhd]
    have heq : 0 + (hd.2 + delta) = (0 + hd.2) + delta := by omega
    rw [heq, hshift]

private theorem tcDamageTo_push (xs : Array (ObjectId × Int)) (bid id : ObjectId) (amt : Int) :
    (xs.push (bid, amt)).foldl (fun n x => if x.1 == id then n + x.2 else n) 0 =
      xs.foldl (fun n x => if x.1 == id then n + x.2 else n) 0 +
        if bid == id then amt else 0 := by
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Array.foldl_toList]
  split <;> omega

private theorem damageAssignedTo_append (as1 as2 : Array CreatureCombatAssignment) (id : ObjectId) :
    damageAssignedTo (as1 ++ as2) id = damageAssignedTo as1 id + damageAssignedTo as2 id := by
  have hshift : ∀ (ls : List CreatureCombatAssignment) (init : Int),
      ls.foldl (fun acc a => acc + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0) init =
        init + ls.foldl (fun acc a => acc + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0) 0 := by
    intro ls
    induction ls with
    | nil => intro init; simp only [List.foldl_nil, Int.add_zero]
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

private theorem damageAssignedTo_singleton (a : CreatureCombatAssignment) (id : ObjectId) :
    damageAssignedTo #[a] id =
      a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0 := by
  unfold damageAssignedTo
  rw [← Array.foldl_toList]
  change 0 + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0 = _
  omega

private theorem damageAssignedTo_single_pair (srcId bid id : ObjectId) (amt : Int) :
    damageAssignedTo #[{ source := srcId, toCreatures := #[(bid, amt)] }] id =
      if bid == id then amt else 0 := by
  rw [damageAssignedTo_singleton]
  change (if bid == id then (0 : Int) + amt else 0) = if bid == id then amt else 0
  split <;> omega

private theorem damageAssignedTo_push_single_self (as : Array CreatureCombatAssignment)
    (srcId bid : ObjectId) (amt : Int) :
    damageAssignedTo (as.push { source := srcId, toCreatures := #[(bid, amt)] }) bid =
      damageAssignedTo as bid + amt := by
  rw [damageAssignedTo_push]
  change damageAssignedTo as bid + (if bid == bid then (0 : Int) + amt else 0) = _
  rw [beq_self_eq_true bid]
  simp only [↓reduceIte]
  omega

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

private theorem trample_fold_mem_tc (g : Game) (srcId : ObjectId) (hasDt : Bool)
    (ls : List GameObject) (st : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment)
    (p : ObjectId × Int) (hp : p ∈ st.2.1) :
    p ∈ (ls.foldl (trampleAssignStep g srcId hasDt) st).2.1 := by
  induction ls generalizing st with
  | nil => exact hp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Array.mem_push.mpr (Or.inl hp))

private theorem nodup_singleton_rc {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem array_push_append_eq {α : Type} (xs ys : Array α) (x : α) :
    xs.push x ++ ys = xs ++ (#[x] ++ ys) := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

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
        let need0 := g.lethalDamageStat b - b.status.damage
        need0 ≤ damageAssignedTo res.2.2 b.id ∨
        (∃ a ∈ initAlr, a.toCreatures.any (fun (tid, amt) => tid == b.id && amt > 0) &&
          (match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false)) ∨
        (g.hasDeathtouch src = true ∧
          ∃ amt > 0, (b.id, amt) ∈ res.2.1)) := by
  induction blockers generalizing initRem initTc initAlr with
  | nil =>
    refine ⟨hrem, Int.le_refl _, rfl, hnnTc,
      by simp only [List.foldl_nil, List.map_nil, List.append_nil], hnnAlr,
      ⟨#[], (Array.append_empty (xs := initAlr)).symm,
        fun _ h => absurd h (Array.not_mem_empty _),
        fun _ => by simp only [List.foldl_nil, Int.sub_self]; rfl⟩,
      fun _ _ hb => nomatch hb⟩
  | cons b rest ih =>
    let need := g.lethalRemaining b initAlr (fromDeathtouch := g.hasDeathtouch src)
    let amt := min initRem need
    let nextTc := initTc.push (b.id, amt)
    let singA : CreatureCombatAssignment := { source := src.id, toCreatures := #[(b.id, amt)] }
    let nextAlr := initAlr.push singA
    have hstepEq : trampleAssignStep g src.id (g.hasDeathtouch src) (initRem, initTc, initAlr) b =
        (initRem - amt, nextTc, nextAlr) := rfl
    simp only [List.foldl_cons]
    rw [hstepEq]
    have hneed : 0 ≤ need := lethalRemaining_nonneg g b initAlr (g.hasDeathtouch src)
    have hamt_nn : 0 ≤ amt := Int.le_min.mpr ⟨hrem, hneed⟩
    have hamt_le : amt ≤ initRem := Int.min_le_left _ _
    have hrem1 : 0 ≤ initRem - amt := Int.sub_nonneg.mpr hamt_le
    have hnnTc1 : ∀ p ∈ nextTc, 0 ≤ p.2 := by
      intro p hp
      rcases Array.mem_push.mp hp with hold | rfl
      · exact hnnTc p hold
      · exact hamt_nn
    have hnnAlr1 : ∀ a ∈ nextAlr, ∀ p ∈ a.toCreatures, 0 ≤ p.2 := by
      intro a ha p hp
      rcases Array.mem_push.mp ha with hold | rfl
      · exact hnnAlr a hold p hp
      · simp only [singA, Array.mem_singleton] at hp; subst hp; exact hamt_nn
    have ⟨hr1, hr2, hr3, hr4, hr5, hr6, ⟨extra, hexEq, hexNn, hexSum⟩, hr8⟩ :=
      ih (initRem - amt) nextTc nextAlr hrem1 hnnTc1 hnnAlr1
    have hsum1 : nextTc.foldl (fun acc (_, n) => acc + n) 0 + (initRem - amt) =
        initTc.foldl (fun acc (_, n) => acc + n) 0 + initRem := by
      have hpush := creatureDamageTotal_push initTc b.id amt
      change (initTc.push (b.id, amt)).foldl (fun acc (_, m) => acc + m) 0 + (initRem - amt) =
        initTc.foldl (fun acc (_, m) => acc + m) 0 + initRem
      rw [hpush]
      omega
    refine ⟨hr1, Int.le_trans hr2 (by omega), hr3.trans hsum1, hr4, ?_, hr6, ?_, ?_⟩
    · rw [hr5]
      dsimp only [nextTc]
      rw [Array.toList_push, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    · refine ⟨#[singA] ++ extra, ?_, ?_, ?_⟩
      · rw [hexEq]; exact array_push_append_eq initAlr extra singA
      · intro a ha p hp
        rcases Array.mem_append.mp ha with h1 | h2
        · simp only [Array.mem_singleton] at h1; subst h1
          simp only [singA, Array.mem_singleton] at hp; subst hp; exact hamt_nn
        · exact hexNn a h2 p hp
      · intro id
        rw [damageAssignedTo_append, hexSum id, damageAssignedTo_single_pair]
        dsimp only [nextTc]
        rw [tcDamageTo_push]
        omega
    · intro hpos b' hb'
      rcases List.mem_cons.mp hb' with hbb | hrest
      · subst b'
        have hamt_eq : amt = need := by
          have hlt : amt < initRem := by omega
          exact Int.min_eq_right (by dsimp only [amt] at hlt; omega)
        have hle_dmg : damageAssignedTo nextAlr b.id ≤
            damageAssignedTo (rest.foldl (trampleAssignStep g src.id (g.hasDeathtouch src))
              (initRem - amt, nextTc, nextAlr)).2.2 b.id := by
          rw [hexEq]
          exact damageAssignedTo_le_of_prefix hexNn b.id
        have hstepDmg : damageAssignedTo nextAlr b.id = damageAssignedTo initAlr b.id + amt :=
          damageAssignedTo_push_single_self initAlr src.id b.id amt
        have hneedDef : need =
            let rem := max (g.lethalDamageStat b - b.status.damage - damageAssignedTo initAlr b.id) 0
            let alrDt := initAlr.any (fun a =>
              a.toCreatures.any (fun (tid, m) => tid == b.id && m > 0) &&
                match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false)
            if rem == 0 || alrDt then 0
            else if g.hasDeathtouch src then 1
            else rem := rfl
        dsimp only at hneedDef
        by_cases hrem0 : max (g.lethalDamageStat b - b.status.damage - damageAssignedTo initAlr b.id) 0 = 0
        · left; omega
        · by_cases halrDt : initAlr.any (fun a =>
              a.toCreatures.any (fun (tid, m) => tid == b.id && m > 0) &&
                match g.findObject? a.source with | some s => g.hasDeathtouch s | none => false) = true
          · right; left
            obtain ⟨i, hi, hpred⟩ := Array.any_eq_true.mp halrDt
            exact ⟨initAlr[i], Array.getElem_mem hi, hpred⟩
          · have hrem0F : (max (g.lethalDamageStat b - b.status.damage - damageAssignedTo initAlr b.id) 0 == 0) = false :=
              beq_false_of_ne hrem0
            have halrDtF := Bool.eq_false_iff.mpr halrDt
            rw [hrem0F, halrDtF] at hneedDef
            simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hneedDef
            by_cases hdt : g.hasDeathtouch src = true
            · rw [hdt] at hneedDef
              simp only [↓reduceIte] at hneedDef
              right; right
              refine ⟨hdt, 1, by omega, ?_⟩
              have hmem1 : (b.id, (1 : Int)) ∈ nextTc := by
                rw [← hneedDef, ← hamt_eq]; exact Array.mem_push.mpr (Or.inr rfl)
              exact trample_fold_mem_tc g src.id (g.hasDeathtouch src) rest _ _ hmem1
            · have hdtF := Bool.eq_false_iff.mpr hdt
              rw [hdtF] at hneedDef
              simp only [Bool.false_eq_true, ↓reduceIte] at hneedDef
              left
              omega
      · rcases hr8 hpos b' hrest with h1 | ⟨a, ha, hpred⟩ | h3
        · exact Or.inl h1
        · rcases Array.mem_push.mp ha with hold | rfl
          · exact Or.inr (Or.inl ⟨a, hold, hpred⟩)
          · simp only [singA, Bool.and_eq_true, hfind] at hpred
            obtain ⟨hcr, hdt⟩ := hpred
            obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp hcr
            have hi0 : i = 0 := by simp only [Array.size_singleton] at hi; omega
            subst hi0
            simp only [Array.getElem_singleton, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
            obtain ⟨hbid, hamtPos⟩ := hp
            right; right
            refine ⟨hdt, amt, hamtPos, ?_⟩
            have hmem1 : (b'.id, amt) ∈ nextTc := by
              rw [← hbid]; exact Array.mem_push.mpr (Or.inr rfl)
            exact trample_fold_mem_tc g src.id (g.hasDeathtouch src) rest _ _ hmem1
        · exact Or.inr (Or.inr h3)

private theorem defaultCombatAssignment_trample_live_ok
    (g : Game) (src : GameObject) (already batch tail : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hrole : src.status.attacking = true)
    (hpos : 0 < (g.blockersOf src.id).size)
    (hndBlk : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (htr : g.hasTrample src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hbatchEq : batch = already ++ #[g.defaultCombatAssignment src true already] ++ tail)
    (hnnAlr : ∀ a ∈ already, ∀ p ∈ a.toCreatures, 0 ≤ p.2)
    (hnnTail : ∀ a ∈ tail, ∀ p ∈ a.toCreatures, 0 ≤ p.2) :
    CombatAssignmentValid g (g.defaultCombatAssignment src true already) true batch := by
  have hdmg_nn : 0 ≤ g.combatDamageAmount src := combatDamageAmount_nonneg g src
  have hne : (g.blockersOf src.id).isEmpty = false := by
    unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
  let res := (g.blockersOf src.id).foldl
    (trampleAssignStep g src.id (g.hasDeathtouch src)) (g.combatDamageAmount src, #[], already)
  have hbatch_asgn : g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := res.2.1, toPlayer := res.1 } := by
    unfold defaultCombatAssignment
    simp only [↓reduceIte, ↓reduceDIte, hpos, htr, hlive, res]
  have hfold := trample_fold_props g src hfind (g.blockersOf src.id).toList
    (g.combatDamageAmount src) #[] already hdmg_nn
    (fun _ h => absurd h (Array.not_mem_empty _)) hnnAlr
  rw [Array.foldl_toList] at hfold
  obtain ⟨hremNn, _, hsumEq, hnnTc, hmapFst, _, ⟨extra, hexEq, _, hexSum⟩, hlethal⟩ := hfold
  have hmapId : res.2.1.toList.map Prod.fst = (g.blockersOf src.id).toList.map (·.id) := by
    simpa only [Array.toList_empty, List.map_nil, List.nil_append] using hmapFst
  have hrecMem : ∀ entry ∈ res.2.1, ∃ r ∈ g.blockersOf src.id, r.id = entry.1 := by
    intro entry hentry
    have h1 : entry.1 ∈ res.2.1.toList.map Prod.fst :=
      List.mem_map.mpr ⟨entry, Array.mem_toList_iff.mpr hentry, rfl⟩
    rw [hmapId] at h1
    obtain ⟨r, hr, hrid⟩ := List.mem_map.mp h1
    exact ⟨r, Array.mem_toList_iff.mp hr, hrid⟩
  rw [hbatch_asgn]
  unfold CombatAssignmentValid
  refine ⟨src, hfind, hbf, hremNn, hnnTc, hmapId ▸ hndBlk, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrecMem
  · simp only [legalCombatDamageRecipients, ↓reduceIte, hne, Bool.false_eq_true, hlive, Bool.not_true]
    refine ⟨hrole, ?_, ?_⟩
    · simpa only [creatureDamageTotal, Array.foldl_empty, Int.zero_add] using hsumEq
    · intro hremPos
      right
      refine ⟨htr, fun b hb => ?_⟩
      have hbL : b ∈ (g.blockersOf src.id).toList := Array.mem_toList_iff.mpr hb
      have hdmgBatch : damageAssignedTo batch b.id =
          damageAssignedTo already b.id +
            res.2.1.foldl (fun n x => if x.1 == b.id then n + x.2 else n) 0 +
            damageAssignedTo tail b.id := by
        rw [hbatchEq, damageAssignedTo_append, damageAssignedTo_append, hbatch_asgn,
          damageAssignedTo_singleton]
      have hres22_dmg : damageAssignedTo res.2.2 b.id =
          damageAssignedTo already b.id +
            res.2.1.foldl (fun n x => if x.1 == b.id then n + x.2 else n) 0 := by
        dsimp only [res]
        rw [hexEq, damageAssignedTo_append, hexSum b.id]
        simp only [Array.foldl_empty, Int.sub_zero]
      have htailNn : 0 ≤ damageAssignedTo tail b.id := damageAssignedTo_nonneg hnnTail b.id
      unfold lethalRemaining
      dsimp only
      rcases hlethal hremPos b hbL with hle | ⟨a, ha, hpred⟩ | ⟨hdt, amt, hamtPos, hmemTc⟩
      · have hzero : max (g.lethalDamageStat b - b.status.damage - damageAssignedTo batch b.id) 0 = 0 := by
          dsimp only [res] at hdmgBatch hres22_dmg
          omega
        simp only [hzero, beq_self_eq_true, Bool.true_or, ↓reduceIte, Int.le_refl]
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
          exact Array.any_eq_true.mpr ⟨j, hj, by
            rw [hjEq]
            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
            exact hamtPos⟩

private theorem defaultCombatAssignment_trample_dead_ok
    (g : Game) (src : GameObject) (already batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hrole : src.status.attacking = true)
    (hpos : 0 < (g.blockersOf src.id).size)
    (hndBlk : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (htr : g.hasTrample src = true)
    (hliveF : g.hasLiveAttackDestination src = false)
    (hnnAlr : ∀ a ∈ already, ∀ p ∈ a.toCreatures, 0 ≤ p.2) :
    CombatAssignmentValid g (g.defaultCombatAssignment src true already) true batch := by
  have hdmg_nn : 0 ≤ g.combatDamageAmount src := combatDamageAmount_nonneg g src
  have hne : (g.blockersOf src.id).isEmpty = false := by
    unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
  let res := (g.blockersOf src.id).foldl
    (trampleAssignStep g src.id (g.hasDeathtouch src)) (g.combatDamageAmount src, #[], already)
  have hfold := trample_fold_props g src hfind (g.blockersOf src.id).toList
    (g.combatDamageAmount src) #[] already hdmg_nn
    (fun _ h => absurd h (Array.not_mem_empty _)) hnnAlr
  rw [Array.foldl_toList] at hfold
  obtain ⟨hremNn, _, hsumEq, hnnTc, hmapFst, _, _, _⟩ := hfold
  have hremNn' : 0 ≤ res.1 := hremNn
  have hmapId : res.2.1.toList.map Prod.fst = (g.blockersOf src.id).toList.map (·.id) := by
    simpa only [Array.toList_empty, List.map_nil, List.nil_append] using hmapFst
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
        rw [← Array.getElem_toList htc]; simp only [hxs, List.getElem_cons_zero]
      simp only [List.set_cons_zero, List.map_cons, hhd]
  have hrecMem' : ∀ entry ∈ tc', ∃ r ∈ g.blockersOf src.id, r.id = entry.1 := by
    intro entry hentry
    have h1 : entry.1 ∈ tc'.toList.map Prod.fst :=
      List.mem_map.mpr ⟨entry, Array.mem_toList_iff.mpr hentry, rfl⟩
    rw [hmapId', hmapId] at h1
    obtain ⟨r, hr, hrid⟩ := List.mem_map.mp h1
    exact ⟨r, Array.mem_toList_iff.mp hr, hrid⟩
  have hbatch_asgn : g.defaultCombatAssignment src true already =
      { source := src.id, toCreatures := tc', toPlayer := 0 } := by
    unfold defaultCombatAssignment
    simp only [↓reduceIte, ↓reduceDIte, hpos, htr, hliveF, Bool.false_eq_true, tc', res]
  rw [hbatch_asgn]
  unfold CombatAssignmentValid
  refine ⟨src, hfind, hbf, Int.le_refl 0, hnnTc', hmapId' ▸ hmapId ▸ hndBlk, ?_, ?_⟩
  · simpa only [legalCombatDamageRecipients, ↓reduceIte] using hrecMem'
  · simp only [legalCombatDamageRecipients, ↓reduceIte, hne, Bool.false_eq_true, hliveF, Bool.not_false]
    refine ⟨hrole, ⟨trivial, ?_⟩, fun h => by omega⟩
    change tc'.foldl (fun acc (_, n) => acc + n) 0 = g.combatDamageAmount src
    dsimp only [tc']
    rw [creatureDamageTotal_set_add htc res.1]
    simpa only [Array.foldl_empty, Int.zero_add] using hsumEq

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
  have hdmg_nn : 0 ≤ g.combatDamageAmount src := combatDamageAmount_nonneg g src
  cases forAttackers with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrole
    unfold CombatAssignmentValid defaultCombatAssignment
    simp only [legalCombatDamageRecipients, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hpos
      have hne : (g.creaturesBlockedBy src).isEmpty = false := by
        unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
      refine ⟨src, hfind, hbf, Int.le_refl 0, ?_, nodup_singleton_rc _, ?_, hrole, rfl, ?_⟩
      · intro entry hentry; simp only [Array.mem_singleton] at hentry; subst hentry; exact hdmg_nn
      · intro entry hentry
        simp only [Array.mem_singleton] at hentry; subst hentry
        exact ⟨(g.creaturesBlockedBy src)[0]'hpos, Array.getElem_mem hpos, rfl⟩
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, creatureDamageTotal,
          creatureDamageTotal_singleton]
    · rename_i hzero
      have hemp : (g.creaturesBlockedBy src).isEmpty = true := by
        unfold Array.isEmpty; simp only [decide_eq_true_eq]; omega
      refine ⟨src, hfind, hbf, Int.le_refl 0,
        fun _ h => absurd h (Array.not_mem_empty _),
        List.nodup_nil,
        fun _ h => absurd h (Array.not_mem_empty _),
        hrole, rfl, ?_⟩
      simp only [hemp, ↓reduceIte, creatureDamageTotal, Array.foldl_empty]
  | true =>
    simp only [↓reduceIte] at hrole
    have hndBlk := hnodupBlockers rfl
    by_cases hpos : 0 < (g.blockersOf src.id).size
    · by_cases htr : g.hasTrample src = true
      · obtain ⟨tail, hbatchEq, hnnAlr, hnnTail⟩ := hbatch
        by_cases hlive : g.hasLiveAttackDestination src = true
        · exact defaultCombatAssignment_trample_live_ok g src already batch tail
            hfind hbf hrole hpos hndBlk htr hlive hbatchEq hnnAlr hnnTail
        · exact defaultCombatAssignment_trample_dead_ok g src already batch
            hfind hbf hrole hpos hndBlk htr (Bool.eq_false_iff.mpr hlive) hnnAlr
      · have htrF : g.hasTrample src = false := Bool.eq_false_iff.mpr htr
        have hne : (g.blockersOf src.id).isEmpty = false := by
          unfold Array.isEmpty; simp only [decide_eq_false_iff_not]; omega
        have hasgn : g.defaultCombatAssignment src true already =
            { source := src.id, toCreatures := #[((g.blockersOf src.id)[0]'hpos |>.id, g.combatDamageAmount src)] } := by
          unfold defaultCombatAssignment
          simp only [↓reduceIte, ↓reduceDIte, hpos, htrF, Bool.false_eq_true]
        rw [hasgn]
        unfold CombatAssignmentValid
        refine ⟨src, hfind, hbf, Int.le_refl 0, ?_, nodup_singleton_rc _, ?_, ?_⟩
        · intro entry hentry; simp only [Array.mem_singleton] at hentry; subst hentry; exact hdmg_nn
        · intro entry hentry
          simp only [Array.mem_singleton] at hentry; subst hentry
          exact ⟨(g.blockersOf src.id)[0]'hpos, by
            simp only [legalCombatDamageRecipients, ↓reduceIte]
            exact Array.getElem_mem hpos, rfl⟩
        · simp only [legalCombatDamageRecipients, ↓reduceIte, hne, Bool.false_eq_true]
          refine ⟨hrole, ?_, fun h => by omega⟩
          split
          · exact ⟨trivial, creatureDamageTotal_singleton _ _⟩
          · rw [creatureDamageTotal, creatureDamageTotal_singleton]; omega
    · have hemp : (g.blockersOf src.id).isEmpty = true := by
        unfold Array.isEmpty; simp only [decide_eq_true_eq]; omega
      by_cases hcond : ((src.status.blocked && !g.hasTrample src && !g.creatureMayAssignDamageAsUnblocked src) ||
          !g.hasLiveAttackDestination src) = true
      · have hasgn : g.defaultCombatAssignment src true already = { source := src.id } := by
          unfold defaultCombatAssignment
          simp only [↓reduceIte, ↓reduceDIte, hpos, hcond]
        rw [hasgn]
        unfold CombatAssignmentValid
        refine ⟨src, hfind, hbf, Int.le_refl 0,
          fun _ h => absurd h (Array.not_mem_empty _),
          List.nodup_nil,
          fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
        simp only [legalCombatDamageRecipients, ↓reduceIte, hemp]
        refine ⟨hrole, rfl, ?_⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with h1 | h2
        · simp only [h1, ↓reduceIte]
        · split
          · trivial
          · simp only [h2, Bool.not_false, ↓reduceIte]
      · have hcondF := Bool.eq_false_iff.mpr hcond
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcondF
        have hasgn : g.defaultCombatAssignment src true already =
            { source := src.id, toPlayer := g.combatDamageAmount src } := by
          unfold defaultCombatAssignment
          simp only [↓reduceIte, ↓reduceDIte, hpos, hcondF.1, hcondF.2,
            Bool.not_true, Bool.or_false, Bool.false_eq_true]
        rw [hasgn]
        unfold CombatAssignmentValid
        refine ⟨src, hfind, hbf, hdmg_nn,
          fun _ h => absurd h (Array.not_mem_empty _),
          List.nodup_nil,
          fun _ h => absurd h (Array.not_mem_empty _), ?_⟩
        simp only [legalCombatDamageRecipients, ↓reduceIte, hemp, hcondF.1, hcondF.2,
          Bool.false_eq_true, Bool.not_true]
        exact ⟨hrole, rfl, Or.inl trivial⟩

/-- CR 702.98a: A creature with Unleash that has one or more `+1/+1` counters on it cannot
be declared as a blocker (`Game.canBlock = false`). -/
theorem canBlock_unleash_with_counter_false (g : Game) (blocker attacker : GameObject)
    (hunl : g.hasUnleash blocker = true)
    (hcnt : 0 < blocker.status.plusOnePlusOne) :
    g.canBlock blocker attacker = false := by
  unfold Game.canBlock
  simp [hunl, hcnt]

/-- CR 702.98a: Any legal blocker (`Game.canBlock = true`) that currently has Unleash must have
zero `+1/+1` counters on it. -/
theorem canBlock_true_implies_unleash_zero_counters (g : Game) (blocker attacker : GameObject)
    (hblk : g.canBlock blocker attacker = true)
    (hunl : g.hasUnleash blocker = true) :
    blocker.status.plusOnePlusOne = 0 := by
  match hcnt : blocker.status.plusOnePlusOne with
  | 0 => rfl
  | n + 1 =>
    have hpos : 0 < blocker.status.plusOnePlusOne := by rw [hcnt]; exact Nat.succ_pos n
    have hfalse := canBlock_unleash_with_counter_false g blocker attacker hunl hpos
    rw [hfalse] at hblk
    exact Bool.noConfusion hblk

end Game
end Mtg.Engine
